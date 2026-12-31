module

public import QGCT.Masking.NoiseRates
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sharp exponential precision for polynomially bounded sample orders

At noise c⁻ⁿ with c > 0, total variation and single even tensor
entries preserve both polynomial classes exactly when c ≥ 2 and
the queried order dominates n / log n. This comparison concerns
the exponential base. Polynomial factors in the precision matter.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch Filter Asymptotics

namespace Noise

variable {T : ℕ → ℕ} {c : ℝ}

theorem growth_geometric {p : ℕ → ℕ} (hp : PolynomiallyBounded p) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ n in atTop, (p n : ℝ) ≤ b^n := by
  obtain ⟨k,hk⟩ := hp
  have hh := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k hb).bound
    (by norm_num : (0:ℝ) < 1)
  have hb₀ : 0 ≤ b := le_trans zero_le_one hb.le
  filter_upwards [hk,hh] with n hn he
  apply (Nat.cast_le (α := ℝ) |>.mpr hn).trans
  simpa [Real.norm_of_nonneg (pow_nonneg hb₀ n)] using he

theorem gap_geometric (hp : PolynomiallyBounded T) (hc : 0 < c) (hl : c < 2) :
    ∃ F G : Tables, ¬ Comparable F G ∧ ∀ᶠ n in atTop,
      TVClose (F n) (G n) (2*T n) (1/c^n) ∧ EvenClose (F n) (G n) (T n) (1/c^n) := by
  obtain ⟨F,G,he,hg,hb⟩ := gap
  have hh : PolynomiallyBounded (fun n => 4*(2*T n)^2) := by fun_prop
  refine ⟨F,G,?_,?_⟩
  · intro hfg
    have hG : PolynomiallyBounded (fun n => size (G n)) :=
      (show PolynomiallyBounded (fun n => 10*n^2+10) by fun_prop).mono_of_le hg
    obtain ⟨n,_,hn⟩ := (hb _ (hfg.1.mpr hG)).exists
    exact hn.false
  filter_upwards [growth_geometric hh ((one_lt_div hc).mpr hl)] with n hn
  let d := 2*T n
  have h₁ : 4*(d:ℝ)^2 ≤ 2^n/c^n := by
    rw [div_pow] at hn
    simpa [d] using hn
  have h₂ : 4*(d:ℝ)*↑(d-1 : ℕ) / 2^n ≤ 1/c^n := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^n),one_div,inv_mul_eq_div]
    refine le_trans ?_ h₁
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  constructor
  · intro S hs
    apply (he n d S hs).trans
    exact le_trans (by gcongr; norm_num) h₂
  intro xs
  exact ((he n).entries d d le_rfl xs).trans h₂

theorem scale_large (ht : Scale T) (r : ℕ) : ∀ᶠ n in atTop, r ≤ T n := by
  obtain ⟨p,hp⟩ := ht.resolves
  filter_upwards [hp,power_domination (p*r),eventually_ge_atTop 1] with n hn he h1
  by_contra! h
  rw [pow_mul] at he
  have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans hn
  exact he.not_ge (hh.trans (Nat.pow_le_pow_right (pow_pos h1 _) (by omega)))

theorem fixed_room (ht : Scale T) (r : ℕ) :
    Scale (fun n => 2*T n - (r+1)) := by
  rw [scale_iff_bigO]
  apply ((scale_iff_bigO _).mp ht).trans
  apply IsBigO.of_bound 1
  filter_upwards [scale_large ht (r+1)] with n hn
  simp only [Real.norm_natCast,one_mul]
  exact Nat.cast_le.mpr (by omega)

theorem geometric_room (ht : Scale T) (hc : 2 ≤ c) :
    LogRoom (fun n => 2*T n) (fun _ => 8) (fun n => 1/c^n) := by
  refine ⟨fixed_room ht _,Eventually.of_forall fun n => ?_⟩
  have hp : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have he : 1/c^n * 2^n ≤ 1 := by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ (by norm_num) hc _
  have hs : (1/c^n * 2^n)^2 < 2*2^n := by
    have hh := pow_le_pow_left₀ (by positivity) he 2
    have h₁ : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    linarith
  exact ⟨hs,1,by decide,he.trans (by norm_num),by norm_num; simpa using he⟩

theorem geometric_tv_iff (hp : PolynomiallyBounded T) (hc : 0 < c) :
    Preserves (fun n f g => TVClose f g (2*T n) (1/c^n)) ↔
      2 ≤ c ∧ (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => (T n:ℝ)) := by
  rw [← scale_iff_bigO]
  constructor
  · intro h
    refine ⟨?_,necessary h ?_⟩
    · by_contra! hl
      obtain ⟨F,G,hn,he⟩ := gap_geometric hp hc hl
      exact hn (h F G (he.mono fun _ hh => hh.1))
    intro n f g ha S hs
    have hh : EntryClose f g (2*T n) 0 := by
      intro ℓ hℓ xs
      simp [ha _ hℓ]
    apply (hh.tvClose S hs).trans
    simp only [zero_mul,zero_pow (by decide : 2 ≠ 0),zero_div]
    positivity
  rintro ⟨hl,ht⟩ F G hh
  apply (tv_room ht).tv
  filter_upwards [hh,scale_large ht 2,eventually_ge_atTop 2] with n hn hT h2
  intro S hs
  apply (hn S hs).trans
  have h₁ : (2:ℝ) ≤ (min n (T n) : ℕ) := by exact_mod_cast le_min h2 hT
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul h₁ (pow_le_pow_left₀ (by norm_num) hl _) (by positivity) (by positivity)

theorem geometric_even_iff (hp : PolynomiallyBounded T) (hc : 0 < c) :
    Preserves (fun n f g => EvenClose f g (T n) (1/c^n)) ↔
      2 ≤ c ∧ (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => (T n:ℝ)) := by
  rw [← scale_iff_bigO]
  constructor
  · intro h
    refine ⟨?_,necessary h ?_⟩
    · by_contra! hl
      obtain ⟨F,G,hn,he⟩ := gap_geometric hp hc hl
      exact hn (h F G (he.mono fun _ hh => hh.2))
    intro n f g ha xs
    rw [ha _ le_rfl,sub_self,abs_zero,zero_div]
    positivity
  rintro ⟨hl,ht⟩ F G hh
  exact (geometric_room ht hl).even hh

end Noise

end QGCT.Masking
