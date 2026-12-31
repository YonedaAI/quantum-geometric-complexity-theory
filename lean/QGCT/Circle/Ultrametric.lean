module

public import QGCT.Circle.Correction

/-!
# A fixed correction cannot mask nonintegral growth
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Filter Polynomial
variable {n r s q : ℕ} {a : ℂ} {z : Fin n → ℂ}

theorem unit_at (V : ValuationSubring ℂ) (hq : 0 < q) {u : ℂ} (hu : u ^ q = 1) :
    V.valuation u = 1 := by
  apply (pow_left_inj₀ zero_le zero_le hq.ne').mp
  rw [← map_pow,hu,map_one,one_pow]

theorem bounded (V : ValuationSubring ℂ) (hq : 0 < q) (hz : ∀ i, z i ^ q = 1)
    (j : ℕ) : V.valuation ((nodes z).coeff j) ≤ 1 :=
  (V.valuation_le_one_iff _).mpr (coefficients V.toSubring
    (fun i => V.mem_of_valuation_le_one _ (unit_at V hq (hz i)).le) j)

theorem leading (V : ValuationSubring ℂ) (hq : 0 < q) (hz : ∀ i, z i ^ q = 1)
    (ha : 1 < V.valuation a) (hs : 0 < s) : V.valuation (prefixValue z s a⁻¹) = 1 := by
  let v := V.valuation
  let f := fun j : ℕ => if j < s then (nodes z).coeff j * (a⁻¹)^j else 0
  have hc : v (f 0) = 1 := by
    rw [show f 0 = (nodes z).coeff 0 by simp [f,hs],coeff_zero_eq_eval_zero,nodes,
      eval_prod,map_prod]
    refine prod_eq_one fun i _ => ?_
    rw [eval_sub,eval_X,eval_C,zero_sub,Valuation.map_neg]
    exact unit_at V hq (hz i)
  refine (v.map_sum_eq_of_lt (f := f) (mem_range.mpr (Nat.succ_pos n)) ?_).trans hc
  intro j hj
  have hj0 : j ≠ 0 := by simpa using (mem_sdiff.mp hj).2
  rw [hc]
  unfold f
  split
  · rw [map_mul,map_pow,map_inv₀]
    apply lt_of_le_of_lt (mul_le_of_le_one_left zero_le (bounded V hq hz j))
    exact pow_lt_one₀ zero_le ((inv_lt_one₀ (zero_lt_one.trans ha)).mpr ha) hj0
  · rw [map_zero]
    exact zero_lt_one

theorem nonintegral (ha : ¬ IsIntegral ℤ a) (c : Fin r → ℂ) :
    ∀ᶠ s : ℕ in atTop, ∀ n, ∀ z : Fin n → ℂ, ∀ q : ℕ, 0 < q →
      (∀ i, z i ^ q = 1) → ¬ Corrected z s a c := by
  obtain ⟨V,C,hv,hc⟩ := Marked.scale ha c
  filter_upwards [eventually_gt_atTop C] with s hs
  intro n z q hq hz he
  have hh : V.valuation (fringe z s c) ≤ V.valuation a ^ C := by
    refine V.valuation.map_sum_le fun i _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (bounded V hq hz _)).trans (hc i)
  rw [← show a^s * prefixValue z s a⁻¹ = _ from he,map_mul,map_pow,
    leading V hq hz hv (by omega),mul_one] at hh
  exact (pow_lt_pow_right₀ hv hs).not_ge hh

end QGCT.Circle
