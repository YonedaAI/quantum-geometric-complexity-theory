module

public import QGCT.Masking.QueryFusionConverse

/-!
# Changing the precision base upon passage to a smaller cube

When m is floor(αn), the effective precision base on the quotient is
b^(1/α). A strict margin above it absorbs the rounding error.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}

def adjust (α b : ℝ) := b ^ α⁻¹

theorem adjust_eq (ha : 0 < α) (hb : 0 ≤ b) : (adjust α b)^α = b :=
  Real.rpow_inv_rpow hb ha.ne'

theorem adjust_le (ha : 0 < α) (hl : α ≤ 1) (hb : 1 ≤ b) : b ≤ adjust α b := by
  have hu : 1 ≤ α⁻¹ := (one_le_inv₀ ha).mpr hl
  exact (Real.rpow_one b).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hb hu)

theorem admitted_iff (ha : 0 < α) (hb : 0 ≤ b) :
    (2:ℝ)^(c+1) ≤ (adjust α b)^2 ↔ rate α c ≤ b^2 := by
  have hs : 0 ≤ adjust α b := by unfold adjust; positivity
  have he (x : ℝ) (hx : 0 ≤ x) (t : ℕ) : (x^t)^α = (x^α)^t := by
    rw [← Real.rpow_natCast_mul hx,mul_comm,Real.rpow_mul_natCast hx]
  rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) ha,he _ (by norm_num),
    he _ hs,adjust_eq ha hb,rate]

theorem adjusted (ha : 0 < α) (hl : α ≤ 1) (hb : 1 ≤ b) (hu : adjust α b < a) :
    ∃ v : ℝ, b < v ∧ ∀ᶠ n in atTop, v^n ≤ a^(width α n) := by
  have hp := hb.trans (adjust_le ha hl hb)
  have ht := hp.trans hu.le
  have hw : b < a^α := (adjust_eq ha (zero_le_one.trans hb)).symm.trans_lt
    ((Real.rpow_lt_rpow_iff (zero_le_one.trans hp) (zero_le_one.trans ht) ha).mpr hu)
  obtain ⟨v,hv,hv'⟩ := exists_between hw
  have hv₀ : 0 < v := zero_lt_one.trans_le (hb.trans hv.le)
  refine ⟨v,hv,?_⟩
  filter_upwards [Dense.growth (show PolynomiallyBounded (fun _ => ⌈a⌉₊)
    by fun_prop) hv₀ hv'] with n hn
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le ht)
  apply ((mul_le_mul_of_nonneg_right (Nat.le_ceil a) (by positivity)).trans hn).trans
  rw [mul_comm a,← pow_succ,← Real.rpow_mul_natCast (zero_le_one.trans ht),
    ← Real.rpow_natCast,Nat.cast_succ]
  exact Real.rpow_le_rpow_of_exponent_le ht (Nat.lt_floor_add_one _).le

theorem signed {P : Chart n m} {f g : BooleanFunction m} {L : Set ℕ}
    (h : Signed L f g) : Signed L (f ∘ P.drop) (g ∘ P.drop) := by
  intro d hd xs
  have hh : normalized (f ∘ P.drop) xs = normalized (g ∘ P.drop) xs := by
    rw [P.pull,P.pull,normalized,normalized,h d hd]
  exact (div_left_inj₀ (by positivity : (2:ℝ)^n ≠ 0)).mp hh

theorem tail (ha : 0 < α) (hl : α ≤ 1) (hb : 1 ≤ b)
    (hw : Mixed.high_capped W (adjust α b)) :
    ∃ a : ℝ, 1 < a ∧ ∃ D, PolynomiallyBounded D ∧ ∃ v : ℝ, b < v ∧
      ∀ᶠ n in atTop, ∀ (P : Chart n (width α n)) f g,
        Signed (Mixed.admitted W (adjust α b) n) f g →
        Band f g (D n) (a^width α n) → Mixed.Reads W v n (f ∘ P.drop) (g ∘ P.drop) := by
  obtain ⟨j,hj,he⟩ := Mixed.cutoff (adjust α b)
  obtain ⟨u,hu,ht⟩ := Mixed.margin hj
  have hu' := (adjust_le ha hl hb).trans_lt hu
  have hp : 0 < u := (zero_lt_one.trans_le hb).trans hu'
  obtain ⟨a,ha',hh⟩ := Joint.tail hp ht
  obtain ⟨v,hv,hv'⟩ := adjusted ha hl hb hu
  obtain ⟨D,hD,hd⟩ := hw
  have hv₀ := (zero_lt_one.trans_le hb).trans hv
  refine ⟨a,ha',D,hD,v,hv,?_⟩
  filter_upwards [hv',hd] with n hn hm
  intro P f g hs h d c hc xs
  rcases Nat.eq_zero_or_pos c with rfl|hc'
  · rw [pow_zero,pow_zero,sub_self,abs_zero,zero_div]
    positivity
  rcases le_or_gt c j with hu|hu
  · rw [signed (P := P) hs d ⟨c,hc,hc',(he c hc').mp hu⟩ xs,sub_self,abs_zero,zero_div]
    positivity
  rw [← discrepancy,P.pull,P.pull,discrepancy]
  apply le_trans _ (one_div_le_one_div_of_le (by positivity) hn)
  exact hh h d (hm d c hc hc' (lt_of_not_ge fun hy => hu.not_ge ((he c hc').mpr hy))) c hu _

end Coherent.Quotients.Fusion

end QGCT.Masking
