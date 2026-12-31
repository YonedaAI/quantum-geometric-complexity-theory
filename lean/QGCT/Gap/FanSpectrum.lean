module

public import QGCT.Gap.FreeInflation

/-!
# A linear number of possible periods at one fixed arity

At each arity n ≥ 9 every threshold from 2 through floor(n/3) is
attained by a fully essential self-dual singleton of decrease four.
Even the complete sequence of short-batch costs leaves multiple
possible rates.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fan

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open FourCube

variable {n m : ℕ} {f : BooleanFunction n}

theorem value_multiple {g b : ℕ} (hm : 2 ≤ m) (h : (g:ℝ) = b*(3-1/(m:ℝ))) : m ∣ b := by
  have he : (g:ℝ)*m+b = (3*b)*m := by
    rw [h]
    field_simp
    ring
  have hh : g*m+b = (3*b)*m := by exact_mod_cast he
  exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp
    (hh.symm ▸ dvd_mul_left m (3*b))

theorem two_budget (b : ℕ) (hb : 0 < b) :
    (∃ p : SubmodPrice 7 b, AttainsProfile 2 {Seven.low} p) ↔ 2 ∣ b := by
  constructor
  · rintro ⟨p,_,he⟩
    rw [div_eq_iff (by positivity),mul_comm,Seven.low_rate] at he
    apply value_multiple (g := p.value {Seven.low}) (by decide)
    rw [he]
    norm_num
  intro h
  have ht := Seven.path_decrease Seven.low_path
  obtain ⟨p,hp,he⟩ := (inversion_budget_iff ht hb).mpr
    (by rw [show excess 4 = 1 by decide,show slots 4 = 2 by decide]; simpa)
  refine ⟨p,hp.inversion.1,?_⟩
  rw [he,inversion_rate_formula ht,Seven.low_rate]
  norm_num [show level 4 = 2 by decide,show slots 4 = 2 by decide,show excess 4 = 1 by decide]

structure Witness (m : ℕ) (f : BooleanFunction n) : Prop where
  dual : SelfDual f
  uses : UsesEveryBit f
  ht : decrease (panel {f}) = 4
  single : profileCost 2 {f} = 3
  rate : invariantRate 2 {f} = 3-1/(m:ℝ)
  batch : ∀ N, invariantCost 2 {f} N + N/m = 3*N
  budgets : ∀ b, 0 < b → ((∃ p : SubmodPrice n b, AttainsProfile 2 {f} p) ↔ m ∣ b)

theorem witness (hm : 3 ≤ m) : Witness m (target hm) :=
  ⟨target_dual hm,essential hm,height hm,one_exact hm,rate_value hm,every_exact hm,fun _ => budget hm⟩

theorem two_witness : Witness 2 Seven.low := by
  refine ⟨Seven.low_dual,Seven.path_uses Seven.low_path,Seven.path_decrease Seven.low_path,
    Seven.low_one,by rw [Seven.low_rate]; norm_num,?_,two_budget⟩
  intro N
  rw [Seven.low_batch,Nat.ceilDiv_eq_add_pred_div]
  omega

theorem Witness.expand {N : ℕ} (w : Witness m f) (h : 2 ≤ n) (hn : n ≤ N) :
    ∃ g : BooleanFunction N, Witness m g := by
  obtain ⟨g,hg,⟨u⟩⟩ := Inflation.extension h hn w.uses
  exact ⟨g,u.selfdual w.dual,hg,u.height.trans w.ht,u.ordinary.trans w.single,
    u.rate.trans w.rate,fun j => by rw [u.batch,w.batch],
    fun b hb => (u.budgets b).trans (w.budgets b hb)⟩

theorem spectrum (hn : 7 ≤ n) (hm : 2 ≤ m) (hl : 3*m ≤ n) :
    ∃ f : BooleanFunction n, Witness m f := by
  rcases Nat.eq_or_lt_of_le hm with he | ht
  · subst m
    exact two_witness.expand (by decide) hn
  exact (witness ht).expand (by omega) (by omega)

theorem Witness.saving (w : Witness m f) (hm : 2 ≤ m) (N : ℕ) :
    invariantCost 2 {f} N < N*profileCost 2 {f} ↔ m ≤ N := by
  rw [w.single]
  have hh := w.batch N
  by_cases h : N < m
  · rw [Nat.div_eq_of_lt h] at hh
    omega
  have hp := Nat.div_pos (le_of_not_gt h) (by omega)
  omega

theorem Witness.period (w : Witness m f) (hm : 2 ≤ m) (N : ℕ) :
    (invariantCost 2 {f} N : ℝ) = N*invariantRate 2 {f} ↔ m ∣ N := by
  rw [w.rate]
  refine ⟨value_multiple hm,?_⟩
  rintro ⟨j,rfl⟩
  have hh := w.batch (m*j)
  rw [Nat.mul_div_cancel_left _ (by omega)] at hh
  have he : (invariantCost 2 {f} (m*j) : ℝ) + j = 3*(m:ℝ)*j := by
    rw [mul_assoc]
    exact_mod_cast hh
  push_cast
  rw [mul_sub,← mul_div_assoc,mul_one,mul_comm (m:ℝ),mul_div_cancel_right₀ _ (by positivity)]
  linarith

theorem Witness.reserve (w : Witness m f) (hm : 2 ≤ m) {N g : ℕ} {Z : Multiset (Pool n)}
    (h : Run (invariantRules n 2) (Z+N • {∅}) (Z+N • {{f}}) g) :
    invariantCost 2 {f} N ≤ g := by
  have hh := invariant_reserve_bound h
  rw [w.rate,mul_sub,← mul_div_assoc,mul_one,sub_le_iff_le_add] at hh
  have hl : (3*N-g:ℕ) ≤ N/m := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    rcases le_total (3*N) g with h₁ | h₁
    · rw [Nat.sub_eq_zero_of_le h₁,zero_mul]
      exact Nat.zero_le _
    have hu : ((3*N-g:ℕ):ℝ) ≤ N/(m:ℝ) := by
      rw [Nat.cast_sub h₁]
      push_cast
      linarith only [hh]
    exact_mod_cast (le_div_iff₀ (by positivity)).mp hu
  have := w.batch N
  omega

theorem indistinguishable (hm : 2 ≤ m) (hn : 3*(m+1) ≤ n) :
    ∃ f g : BooleanFunction n, Witness m f ∧ Witness (m+1) g ∧
      (∀ N < m, invariantCost 2 {f} N = invariantCost 2 {g} N) ∧
      invariantCost 2 {f} m + 1 = invariantCost 2 {g} m ∧
      invariantRate 2 {f} < invariantRate 2 {g} := by
  obtain ⟨f,hf⟩ := spectrum (by omega : 7 ≤ n) hm (by omega)
  obtain ⟨g,hg⟩ := spectrum (by omega : 7 ≤ n) (by omega : 2 ≤ m+1) hn
  refine ⟨f,g,hf,hg,?_,?_,?_⟩
  · intro N hN
    have h₁ := hf.batch N
    have h₂ := hg.batch N
    rw [Nat.div_eq_of_lt hN] at h₁
    rw [Nat.div_eq_of_lt (by omega : N < m+1)] at h₂
    omega
  · have h₁ := hf.batch m
    have h₂ := hg.batch m
    rw [Nat.div_self (by omega)] at h₁
    rw [Nat.div_eq_of_lt (by omega : m < m+1)] at h₂
    omega
  rw [hf.rate,hg.rate]
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
    (by exact_mod_cast Nat.lt_succ_self m)) _

end QGCT.Gap.Slices.Fan
