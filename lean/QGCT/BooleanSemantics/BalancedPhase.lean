module

public import QGCT.BooleanSemantics.BalancedFunctions
public import QGCT.Transfer.Phase
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Balanced phase profiles and circuit complexity

A truth-table row permutation induces one simultaneous change of basis on
all phase matrices. A projection and a balanced lift can therefore agree on
every conjugacy invariant, even after adjoining arbitrarily many phase slots
that inspect the remaining input coordinates. Nevertheless the gap between
their minimal shared De Morgan circuits is exponential.

The permutation itself is not charged by these invariants. The result does
not assert an efficient implementation of the change of basis.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open Cslib Cslib.Circuits Matrix Finset
open Cslib.Circuits.Boolean (interpretation)
open QGCT.TensorPricing (twoSitePrice)

variable {W : Type*} [Fintype W] [DecidableEq W]
  {ι β T : Type*} {n : ℕ}

/-- The invertible basis permutation induced by a relabeling of inputs. -/
def rowChange (e : Equiv.Perm W) : GL W ℂ where
  val := Equiv.Perm.permMatrix ℂ e
  inv := Equiv.Perm.permMatrix ℂ e⁻¹
  val_inv := by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  inv_val := by rw [← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem rowChange_diagonal (e : Equiv.Perm W) (d : W → ℂ) :
    (rowChange e).val * diagonal d * ((rowChange e)⁻¹).val = diagonal (d ∘ e) := by
  change e.toPEquiv.toMatrix * diagonal d * e.symm.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  exact submatrix_diagonal d _ e.injective

theorem rowChange_phase (e : Equiv.Perm W) (f : W → Bool) :
    (rowChange e).val * Phase.matrix f * ((rowChange e)⁻¹).val = Phase.matrix (f ∘ e) :=
  rowChange_diagonal e (fun i => if f i then -1 else 1)

theorem rowChange_pointed (e : Equiv.Perm W) (f : W → Bool) :
    (rowChange (Equiv.optionCongr e)).val * Phase.pointed f *
      ((rowChange (Equiv.optionCongr e))⁻¹).val = Phase.pointed (f ∘ e) := by
  unfold Phase.pointed
  rw [rowChange_diagonal]
  apply congrArg diagonal
  funext i
  cases i <;> rfl

/-- The observation may take any collection of labeled phase matrices.
Only invariance under a simultaneous change of basis is assumed. -/
def ConjugacyInvariant (D : (ι → Matrix W W ℂ) → T) : Prop :=
  ∀ (U : GL W ℂ) (M : ι → Matrix W W ℂ),
    D (fun i => U.val * M i * (U⁻¹).val) = D M

/-- Each slot is an arbitrary Boolean function of the output and a side label. -/
def phaseSlots (tag : W → β) (test : ι → β → Bool → Bool) (f : W → Bool) :
    ι → Matrix W W ℂ :=
  fun i => Phase.matrix (fun w => test i (tag w) (f w))

theorem phaseSlots_conjugate {g h : W → Bool} {tag : W → β}
    (e : Equiv.Perm W) (hg : g ∘ e = h) (ht : tag ∘ e = tag) (test : ι → β → Bool → Bool) :
    (fun i => (rowChange e).val * phaseSlots tag test g i * ((rowChange e)⁻¹).val) =
      phaseSlots tag test h := by
  funext i
  unfold phaseSlots
  rw [rowChange_phase]
  apply congrArg Phase.matrix
  funext w
  exact congrArg₂ (test i) (congrFun ht w) (congrFun hg w)

theorem ConjugacyInvariant.eq_of_relabeling {D : (ι → Matrix W W ℂ) → T}
    (hD : ConjugacyInvariant D) {g h : W → Bool} {tag : W → β}
    (e : Equiv.Perm W) (hg : g ∘ e = h) (ht : tag ∘ e = tag) (test : ι → β → Bool → Bool) :
    D (phaseSlots tag test g) = D (phaseSlots tag test h) := by
  rw [← hD (rowChange e) (phaseSlots tag test g), phaseSlots_conjugate e hg ht test]

/-- All phase slots can inspect the entire tail of the input and the output.
There is no bound on their number or on their local computation. -/
theorem ConjugacyInvariant.balancedLift_eq
    {D : (ι → Matrix (BitString (n + 1)) (BitString (n + 1)) ℂ) → T}
    (hD : ConjugacyInvariant D) (f : BooleanFunction n)
    (test : ι → BitString n → Bool → Bool) :
    D (phaseSlots Fin.tail test (firstBit n)) = D (phaseSlots Fin.tail test (balancedLift f)) := by
  apply hD.eq_of_relabeling (g := firstBit n) (h := balancedLift f) (tag := Fin.tail)
    (rowInvolution f) (funext (firstBit_rowInvolution f)) _ test
  exact funext fun x => Fin.tail_cons (balancedLift f x) (Fin.tail x)

/-- The standard diagnostics of the project's verifier phase and pointed tensor. -/
structure SamePhaseData (g h : W → Bool) : Prop where
  count : Phase.count g = Phase.count h
  born : Phase.born g = Phase.born h
  trace : (Phase.matrix g).trace = (Phase.matrix h).trace
  determinant : ∀ z : ℂ, (1 - z • Phase.matrix g).det = (1 - z • Phase.matrix h).det
  rank : (1 - Phase.matrix g).rank = (1 - Phase.matrix h).rank
  pointed : (Phase.pointed g).rank = (Phase.pointed h).rank

theorem samePhaseData_of_count {g h : W → Bool} (he : Phase.count g = Phase.count h) :
    SamePhaseData g h := by
  refine ⟨he, ?_, ?_, fun z => ?_, ?_, ?_⟩
  · rw [Phase.born_eq, Phase.born_eq, he]
  · rw [Phase.trace_eq, Phase.trace_eq, he]
  · rw [Phase.local_factor, Phase.local_factor, he]
  · rw [Phase.rank_difference, Phase.rank_difference, he]
  · rw [Phase.rank_pointed, Phase.rank_pointed, he]

theorem SamePhaseData.twoSite {g h : W → Bool} (he : SamePhaseData g h)
    {E : Type*} [PseudoMetricSpace E] (x y : E) :
    twoSitePrice x y (Phase.pointed g) = twoSitePrice x y (Phase.pointed h) := by
  rw [Phase.price_eq, Phase.price_eq, he.count]

theorem balancedLift_phase (f : BooleanFunction n) : SamePhaseData (firstBit n) (balancedLift f) :=
  samePhaseData_of_count ((firstBit_balanced n).trans (balancedLift_balanced f).symm)

/-- The projection has cost zero while the other function is exponentially
costly, despite equal phase profiles and simultaneous conjugacy. -/
theorem exists_balanced_phase_separation (hn : 6 ≤ n) :
    ∃ f : BooleanFunction n, IsBalancedTable (firstBit n) ∧ IsBalancedTable (balancedLift f) ∧
      SamePhaseData (firstBit n) (balancedLift f) ∧
      (∃ U : GL (BitString (n + 1)) ℂ,
        U.val * Phase.matrix (firstBit n) * (U⁻¹).val = Phase.matrix (balancedLift f)) ∧
      complexity interpretation (single (firstBit n)) = 0 ∧
      2 ^ n / (4 * n) < complexity interpretation (single (balancedLift f)) := by
  obtain ⟨f, hf⟩ := exists_hard_balancedLift hn
  refine ⟨f, firstBit_balanced _, balancedLift_balanced _, balancedLift_phase _,
    ⟨rowChange (rowInvolution f), ?_⟩, firstBit_complexity _, hf⟩
  rw [rowChange_phase, show firstBit n ∘ rowInvolution f = balancedLift f from
    funext (firstBit_rowInvolution f)]

end QGCT.BooleanSemantics
