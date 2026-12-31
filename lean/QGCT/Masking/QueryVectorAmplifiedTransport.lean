module

public import QGCT.Masking.QueryVectorSlotPhase

/-!
# Full tensor multiplicity for approximate arithmetic transfers
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
namespace Fiber


open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable (t : CosetSection H)

local notation "V" => (Q → BitString n)


variable {N r c : ℕ} {E : Encoder n j} {π σ : BooleanFunction j}
    {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}
set_option synthInstance.maxSize 2048

/-- With one cheap permutation and arbitrary correction U, the same pair
of decoded tables has amplified defect bounds at both the ordinary and
relative Frobenius operators. -/
theorem Family.amplified_bound (hT : Family E c k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm V) (A B : Q × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    (U : Matrix V V ℂ) :
    let f := π ∘ E.write (T a)
    let g := σ ∘ E.write (T b)
    let D := (2^n)^(H.index-1)*(r+1)
    D ≤ relativeLoss h s t f g ρ U ∧ D ≤ 2*transferLoss h s t f g ρ U := by
  have hh := hT.phase_bound he hπ hσ ρ A B q hc
    (activeSlots_nonempty h s) (activeSlots_nonempty h t)
  rw [Fintype.card_eq_nat_card (α:=Q),← Subgroup.index_eq_card] at hh
  rw [Subsingleton.elim (fun a b : Q => Classical.propDecidable (a=b)) (inferInstance : DecidableEq Q)] at hh
  have hu := phase_loss h s t (π ∘ E.write (T a)) (σ ∘ E.write (T b)) ρ U
  exact ⟨hh.trans hu.1,hh.trans hu.2⟩

theorem Family.raw_bound (hT : Family E c k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm V) (A B : Q × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    (U : Matrix V V ℂ) :
    (2^n)^(H.index-1)*(r+1) ≤ rankBudget h s t (π ∘ E.write (T a))
      (σ ∘ E.write (T b)) ρ U := by
  rw [← transferLoss_rank]
  exact (hT.amplified_bound h s t he hπ hσ ρ A B q hc U).2

theorem Family.isomorphism_bound (hT : Family E c k r T)
    (hj : 0<j) (hk : 6*(j+1)≤k) (he : a ≠ b)
    (U : GL V ℂ) (hU : UniformTransport h (E.write (T a)) (E.write (T b)) U)
    (ρ : Equiv.Perm V) (A B : Q × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k) :
    (2^n)^(H.index-1)*(r+1) ≤ 2*(U.val - basisMap ℂ ρ).rank := by
  let d := CosetSection.chosen H
  let π : BooleanFunction j := fun x => x ⟨0,hj⟩
  have hπ : π ∈ decoders j (2^(j-1)) k :=
    (Component.coord _).mem hj le_rfl hk
  have ht := (hT.amplified_bound h d d he hπ hπ ρ A B q hc U.val).1
  have hm : U * relativeFrob h d (π ∘ E.write (T a)) =
      relativeFrob h d (π ∘ E.write (T b)) * U := by
    have hs : U * probeFrob h d (π ∘ E.write (T a)) =
        probeFrob h d (π ∘ E.write (T b)) * U := hU d π _
    have hz : Commute U (probeFrob h d (fun _ => false : BooleanFunction n)) :=
      hU d (fun _ => false) _
    rw [relativeFrob,relativeFrob,← mul_assoc,hs,mul_assoc,hz.inv_right.eq,mul_assoc]
  have hv : U.val * (relativeFrob h d (π ∘ E.write (T a))).val =
      (relativeFrob h d (π ∘ E.write (T b))).val * U.val := congrArg Units.val hm
  simpa [relativeLoss,hv] using ht

theorem Family.simultaneous {x y δ : ℝ}
    (hT : Family E c k r T) (hE : Bundle d x ε y δ E)
    (hj : 0<j) (hk : 6*(j+1)≤k) (he : a ≠ b) :
    ∃ U : GL V ℂ, PreservesCopy U.val ∧
      UniformTransport h (E.write (T a)) (E.write (T b)) U ∧
      ∀ (N : ℕ) (ρ : Equiv.Perm V) (A B : Q × Fin n ≃ Fin N) (q : Mode),
        q.cost (coordinates (packedPermutation A B ρ)) ≤ k →
          (2^n)^(H.index-1)*(r+1) ≤ 2*(U.val - basisMap ℂ ρ).rank := by
  obtain ⟨U,hc,hU⟩ := (hE.pairwise (T a) (T b)).synchronous.uniform h (by decide)
  exact ⟨U,hc,hU,fun _ => hT.isomorphism_bound h hj hk he U hU⟩

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
