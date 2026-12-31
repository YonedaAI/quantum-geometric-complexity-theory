module

public import QGCT.Masking.QueryMixedWidth

/-!
# Choosing one localization fraction for the entire noisy tail

If b² < 2^(j+2), every cycle count above j allows the same
perturbation family. A constant localization fraction absorbs all
polynomial losses and keeps exponentially many hidden coordinates.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Mixed

variable {D : ℕ → ℕ} {j : ℕ} {a b : ℝ}

theorem budget_poly (h : PolynomiallyBounded D) :
    PolynomiallyBounded (fun n => budget n (D n)) ∧
      PolynomiallyBounded (fun n => 2*overhead n (D n)) := by
  obtain ⟨hc,hm⟩ := Oscillation.poly h
  have he := easyBudget_poly
  unfold budget overhead
  constructor <;> fun_prop

theorem rate (hb : 0 < b) (he : b^2 < 2^(j+2)) :
    ∃ a : ℝ, 1 < a ∧ a^2 ≤ Real.sqrt 2 ∧ (a^2)^(j+1)*b ≤ (Real.sqrt 2)^(j+2) := by
  have h₁ : 1 < Real.sqrt 2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have h₂ : 1 < (Real.sqrt 2)^(j+2) / b := by
    apply (one_lt_div hb).mpr
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rwa [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]
  obtain ⟨u,hu,hu',hu''⟩ := exists_pow_btwn (n := j+1) (by omega) h₂ (by positivity)
  have hv : 1 < u := lt_of_not_ge fun h => hu'.not_ge (pow_le_one₀ hu.le h)
  obtain ⟨a,ha,ha',ha''⟩ := exists_pow_btwn (n := 2) (by decide) (lt_min h₁ hv) (by positivity)
  obtain ⟨hx,hy⟩ := lt_min_iff.mp ha''
  refine ⟨a,lt_of_not_ge fun h => ha'.not_ge (pow_le_one₀ ha.le h),hx.le,?_⟩
  exact (le_div_iff₀ hb).mp ((pow_le_pow_left₀ (by positivity) hy.le _).trans hu''.le)

theorem amplitude_bound (hd : PolynomiallyBounded D) (ha : 1 < a) :
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ n in atTop, ∀ L, P * L ≤ n-1 →
      amplitude n (D n) L ≤ (a^2)^n := by
  obtain ⟨P,hP⟩ := pow_unbounded_of_one_lt 2 ha
  refine ⟨P,Nat.pos_of_ne_zero (fun h => by subst P; norm_num at hP),?_⟩
  filter_upwards [Noise.growth_geometric (budget_poly hd).2 ha] with n hn
  intro L hL
  have hh : (2:ℝ)^L ≤ a^n := by
    apply (pow_le_pow_left₀ (by norm_num) hP.le _).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ ha.le (hL.trans (Nat.sub_le _ _))
  push_cast at hn
  rw [amplitude,← pow_mul,mul_comm 2 n,pow_mul,sq,mul_left_comm]
  exact mul_le_mul hh hn (by positivity) (pow_nonneg (zero_le_one.trans ha.le) _)

theorem tail_bound (hd : PolynomiallyBounded D) (hb : 0 < b) (he : b^2 < 2^(j+2)) :
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ n in atTop, ∀ L, P * L ≤ n-1 →
      ∀ f g : BooleanFunction n, Band f g (D n) (amplitude n (D n) L) →
      ∀ d ≤ D n, ∀ c > j, ∀ xs : Fin d → BitString n,
        |moment f xs ^ c - moment g xs ^ c| / (2^n)^c ≤ 1/b^n := by
  obtain ⟨a,ha,h₁,h₂⟩ := rate hb he
  obtain ⟨P,hP,hu⟩ := amplitude_bound hd ha
  refine ⟨P,hP,?_⟩
  filter_upwards [hu] with n hn
  intro L hL f g h d hD c hc xs
  have hA : 0 ≤ amplitude n (D n) L := by unfold amplitude; positivity
  apply h.approx hD hb hA _ _ hc xs
  · rw [Oscillation.scale,one_mul]
    exact (hn L hL).trans (pow_le_pow_left₀ (by positivity) h₁ _)
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA (hn L hL) _) (by positivity)).trans
    rw [Oscillation.scale,one_mul,← pow_mul _ n (j+2),mul_comm n (j+2),pow_mul,
      ← pow_mul _ n (j+1),mul_comm n (j+1),pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₂ _

end Coherent.Mixed

end QGCT.Masking
