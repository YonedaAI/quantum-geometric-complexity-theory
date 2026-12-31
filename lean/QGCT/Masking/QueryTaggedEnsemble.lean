module

public import QGCT.Masking.QueryTaggedRestricted

/-!
# Small Boolean circuits for restricted parity averages

Interpolation matches each power in the restricted sum by the same
low-cost ensemble of Boolean tables. The uniform estimate then bounds
the proportion of coefficient lists violating a fixed measurement.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Tagged.Restricted

variable {n q d k : ℕ} {S : Finset (BitString n)} {K : Type*} [Field K]
    [Algebra (ZMod 2) K] (W : Finset (BitString n)) (b : BinaryBasis n K) (i : Fin n)

theorem expand (S : Finset (BitString n)) (f : BooleanFunction n) (d : ℕ) :
    total W S f ^ d = ∑ a : Fin d → W, ∏ j, Oscillation.parity f S (a j) := by
  simpa only [prod_const,card_univ,Fintype.card_fin,total,sum_coe_sort] using
    Fintype.prod_sum (fun _ : Fin d => fun a : W => Oscillation.parity f S a)

variable [Fintype K]

theorem shift_sum (hq : d * #S ≤ q) (f : BooleanFunction n) :
    (∑ z : Fin q → K, total W S (Noise.combine (Oscillation.table b i z) f)^d) =
      ∑ z : Fin q → K, total W S (Oscillation.table b i z)^d := by
  simp only [expand]
  rw [sum_comm,sum_comm (γ := Fin q → K)]
  apply sum_congr rfl
  intro a _
  obtain ⟨v,hv⟩ := Oscillation.interpolate b i (fun j => (a j).val) hq f
  apply Fintype.sum_equiv (Equiv.addRight v)
  intro z
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro x hx
  have he : Oscillation.table b i (z + v) (shift (a j) x) =
      Noise.combine (Oscillation.table b i z) f (shift (a j) x) := by
    change coord b i (evaluate (fun u => z u + v u) (encode b (shift (a j) x))) = _
    rw [evaluate_add,coord_add,Noise.combine,← hv j x hx]
    rfl
  exact congrArg sign he.symm

theorem across (hq : d * #S ≤ q) :
    (Fintype.card (BooleanFunction n) : ℝ) * (∑ z : Fin q → K, total W S (Oscillation.table b i z)^d) =
      (Fintype.card (Fin q → K) : ℝ) * ∑ f, total W S f ^ d := by
  have he (z : Fin q → K) : ∑ f, total W S (Noise.combine (Oscillation.table b i z) f)^d =
      ∑ f, total W S f ^ d := by
    have hi : Function.Involutive (Noise.combine (Oscillation.table b i z)) := by
      intro f
      funext x
      simp [Noise.combine]
    exact Equiv.sum_comp (hi.toPerm _) (fun f => total W S f ^ d)
  have hh := sum_congr (s₁ := univ) rfl (fun f _ => (shift_sum W b i hq f).symm)
  rw [sum_comm (f := fun f z => total W S (Noise.combine (Oscillation.table b i z) f)^d)] at hh
  simpa only [he,sum_const,card_univ,nsmul_eq_mul] using hh

theorem bound (hs : S.Nonempty) (hq : (2*k) * #S ≤ q) :
    (∑ z : Fin q → K, total W S (Oscillation.table b i z)^(2*k)) ≤
      ((#W:ℝ) * #S * (2*k))^k * Fintype.card (Fin q → K) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card (BooleanFunction n):ℝ))
  rw [across W b i hq]
  apply (mul_le_mul_of_nonneg_left (uniform W hs k) (by positivity)).trans
  exact le_of_eq (by ring)

theorem fixed_failure (hs : S.Nonempty) (hk : 0 < k) (hq : (2*k) * #S ≤ q) :
    2^k * #{z : Fin q → K | 4*(#W:ℝ)*#S*k < total W S (Oscillation.table b i z)^2} ≤
      Fintype.card (Fin q → K) := by
  rcases W.eq_empty_or_nonempty with rfl|hw
  · simp [total]
  let M : ℝ := #W * (#S:ℝ) * (2*k)
  let B := univ.filter (fun z : Fin q → K => 4*(#W:ℝ)*#S*k < total W S (Oscillation.table b i z)^2)
  have he (z) (hz : z ∈ B) : (2*M)^k ≤ total W S (Oscillation.table b i z)^(2*k) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by unfold M;positivity)
    exact le_trans (le_of_eq (by unfold M;ring)) (mem_filter.mp hz).2.le
  have hh := (sum_le_sum he).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => (even_two_mul k).pow_nonneg _)).trans (bound W b i hs hq))
  rw [sum_const,nsmul_eq_mul,mul_pow,mul_comm, mul_right_comm] at hh
  have hp : 0 < M := by
    have := hw.card_pos
    have := hs.card_pos
    unfold M
    positivity
  have hu : (2:ℝ)^k * #B ≤ Fintype.card (Fin q → K) := by
    apply le_of_mul_le_mul_left _ (pow_pos hp k)
    exact (le_of_eq (by ring)).trans hh
  change 2^k * #B ≤ _
  exact_mod_cast hu

end Coherent.Tagged.Restricted

end QGCT.Masking
