module

public import QGCT.Circle.Recurrence

/-!
# Every single exponential eventually requires twice the horizon

The result includes integral rates, where denominator growth alone
cannot say anything. The threshold depends on the rate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


open Filter QGCT.Marked

variable {n L : ℕ} {a : ℂ} {z : Fin n → ℂ} {m : ℕ → ℝ}

def response (z : Fin n → ℂ) (t : ℕ) (a : ℂ) :=
  ∑ j ∈ range (n+1), (nodes z).coeff j * a ^ (t-j+(j-t))

theorem response_difference (z : Fin n → ℂ) (hL : 0 < L) (ha : a ≠ 0) :
    response z (L-1) a - a * response z L a =
      (1-a^2) * a^(L-1) * prefixValue z L a⁻¹ := by
  unfold response prefixValue
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split
  · rename_i h
    have he : a^(L-1) * (a⁻¹)^j = a^(L-1-j) := by
      rw [inv_pow,← pow_sub₀ _ ha (by omega : j ≤ L-1)]
    rw [show L-1-j+(j-(L-1)) = L-1-j from by omega,
      show L-j+(j-L) = L-1-j+1 from by omega,pow_succ]
    calc
      _ = (1-a^2) * (nodes z).coeff j * a^(L-1-j) := by ring
      _ = _ := by rw [← he]; ring
  · rename_i h
    rw [show L-1-j+(j-(L-1)) = (L-j+(j-L))+1 from by omega,pow_succ]
    ring

theorem Window.single (h : Window z m L) (hL : 0 < L) (hn : n < 2*L)
    (ha : a ≠ 0) (hr : ‖a‖ < 1) (hm : ∀ i, i ≤ L → (m i : ℂ) = a^i) :
    prefixValue z L a⁻¹ = 0 := by
  have he (t : ℕ) (ht : t ≤ L) (hl : n ≤ t+L) : response z t a = 0 := by
    refine Eq.trans ?_ (h t ht hl)
    exact sum_congr rfl fun j hj => by have := mem_range.mp hj; rw [hm _ (by omega)]
  have hh := response_difference z hL ha
  rw [he _ (by omega) (by omega),he _ le_rfl (by omega),mul_zero,sub_zero] at hh
  have hne : 1 - a^2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h0
    have ht := pow_lt_one₀ (norm_nonneg _) hr (by decide : 2 ≠ (0 : ℕ))
    rw [← norm_pow,← h0,norm_one] at ht
    exact lt_irrefl _ ht
  exact (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero hne (pow_ne_zero _ ha))

theorem exact_rate (ha : a ≠ 0) (hr : ‖a‖ < 1) :
    ∀ᶠ L : ℕ in atTop, ∀ {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ}
      {U : Matrix W W ℂ} {v : W → ℂ} {m : ℕ → ℝ}, Matches U v m L →
      0 < q → U ^ q = 1 → (∀ i, i ≤ L → (m i : ℂ) = a^i) → 2*L ≤ Fintype.card W := by
  by_cases hi : IsIntegral ℤ a
  · filter_upwards [cyclotomic hi ha hr,eventually_gt_atTop 0] with L hc hL
    intro W _ _ q U v m hv hq hu hm
    obtain ⟨n,hn,hd,z,hz,hzq,hw⟩ := window hv hq hu
    by_contra! h
    exact hc n hn (by omega) z hz q hq hzq (hw.single hL (by omega) ha hr hm)
  exact Eventually.of_forall fun _ _ _ _ _ _ _ _ hv hq hu hm => hv.atom hq hu hi hm

end QGCT.Circle
