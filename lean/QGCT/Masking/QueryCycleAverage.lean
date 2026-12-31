module

public import QGCT.Masking.QueryCycleOscillation
public import QGCT.Masking.EvaluationCircuit

/-!
# A low-cost ensemble with the same even-moment bounds

Horner evaluation with constant coefficients costs polynomially
many gates. Interpolation matches the uniform average of each
translated parity power involving sufficiently few input points.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits
open Cslib.Circuits.Boolean (interpretation)
open QGCT.Moments
open scoped Classical

namespace Coherent.Oscillation

variable {n q d k : ℕ} {S : Finset (BitString n)} {K : Type*} [Field K]
  [Algebra (ZMod 2) K] (b : BinaryBasis n K) (i : Fin n)

def table (z : Fin q → K) : BooleanFunction n :=
  fun x => coord b i (evaluate z (encode b x))

theorem table_size (z : Fin q → K) :
    size (table b i z) ≤ 2 + evalCost n q := by
  let base : Set (BooleanFunction n) := Set.range (fun z : Bool => fun _ => z)
  have hcst : Synthesis interpretation (inputs n) base 2 := by
    simpa [base] using Synthesis.family (s := inputs n) (fun z : Bool => fun _ => z)
      (fun _ => 1) (fun z => Synthesis.const z)
  have hy : wires b (encode b) ⊆ inputs n ∪ base := by
    rintro _ ⟨r,rfl⟩
    exact Set.mem_union_left _ ⟨r,funext fun x => (coord_encode b r x).symm⟩
  have hz (j : Fin q) : wires b (fun _ : BitString n => z j) ⊆ inputs n ∪ base := by
    rintro _ ⟨r,rfl⟩
    exact Set.mem_union_right _ ⟨coord b r (z j),rfl⟩
  have ht := synthesis_evaluate b (encode b) hy (fun j _ => z j) hz
  exact ((hcst.trans ht).mono .rfl (Set.singleton_subset_iff.mpr ⟨i,rfl⟩) le_rfl).complexity_le

theorem interpolate (a : Fin d → BitString n) (hq : d * #S ≤ q) (f : BooleanFunction n) :
    ∃ v : Fin q → K, ∀ j, ∀ x ∈ S, table b i v (shift (a j) x) = f (shift (a j) x) := by
  let e : Fin d × S ≃ Fin (d * #S) := Fintype.equivFinOfCardEq (by simp)
  let y (u : Fin d × S) := encode b (shift (a u.1) u.2.val)
  let target (w : K) := setCoord b i (f ((encode b).symm w))
  obtain ⟨v,hv⟩ := exists_evaluate_eq (y ∘ e.symm) hq target
  refine ⟨v,fun j x hx => ?_⟩
  have he : evaluate v (encode b (shift (a j) x)) = target (encode b (shift (a j) x)) := by
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,y] using hv (e (j,⟨x,hx⟩))
  simp only [table,he,target,Equiv.symm_apply_apply,coord_setCoord]

theorem expand (S : Finset (BitString n)) (f : BooleanFunction n) (d : ℕ) :
    total S f ^ d = ∑ a : Fin d → BitString n, ∏ j, parity f S (a j) := by
  simpa only [prod_const,card_univ,Fintype.card_fin,total] using
    Fintype.prod_sum (fun _ : Fin d => parity f S)

variable [Fintype K]

theorem shift_sum (hq : d * #S ≤ q) (f : BooleanFunction n) :
    (∑ z : Fin q → K, total S (Noise.combine (table b i z) f)^d) =
      ∑ z : Fin q → K, total S (table b i z)^d := by
  simp only [expand]
  rw [sum_comm,sum_comm (γ := Fin q → K)]
  apply sum_congr rfl
  intro a _
  obtain ⟨v,hv⟩ := interpolate b i a hq f
  apply Fintype.sum_equiv (Equiv.addRight v)
  intro z
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro x hx
  have he : table b i (z + v) (shift (a j) x) =
      Noise.combine (table b i z) f (shift (a j) x) := by
    change coord b i (evaluate (fun u => z u + v u) (encode b (shift (a j) x))) = _
    rw [evaluate_add,coord_add,Noise.combine,← hv j x hx]
    rfl
  exact congrArg sign he.symm

theorem across (hq : d * #S ≤ q) :
    (Fintype.card (BooleanFunction n) : ℝ) * (∑ z : Fin q → K, total S (table b i z)^d) =
      (Fintype.card (Fin q → K) : ℝ) * ∑ f, total S f ^ d := by
  have he (z : Fin q → K) : ∑ f, total S (Noise.combine (table b i z) f)^d =
      ∑ f, total S f ^ d := by
    have hi : Function.Involutive (Noise.combine (table b i z)) := by
      intro f
      funext x
      simp [Noise.combine]
    exact Equiv.sum_comp (hi.toPerm _) (fun f => total S f ^ d)
  have hh := sum_congr (s₁ := univ) rfl (fun f _ => (shift_sum b i hq f).symm)
  rw [sum_comm (f := fun f z => total S (Noise.combine (table b i z) f)^d)] at hh
  simpa only [he,sum_const,card_univ,nsmul_eq_mul] using hh

theorem bound (hs : S.Nonempty) (hq : (2*k) * #S ≤ q) :
    (∑ z : Fin q → K, total S (table b i z)^(2*k)) ≤
      ((2:ℝ)^n * #S * (2*k))^k * Fintype.card (Fin q → K) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card (BooleanFunction n):ℝ))
  rw [across b i hq]
  apply (mul_le_mul_of_nonneg_left (uniform hs k) (by positivity)).trans
  exact le_of_eq (by ring)

end Coherent.Oscillation

end QGCT.Masking
