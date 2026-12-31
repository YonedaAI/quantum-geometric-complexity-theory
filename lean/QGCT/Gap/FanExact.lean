module

public import QGCT.Gap.FanBatch

/-!
# Exact periods at fixed ordinary cost

For every m ≥ 3, the N-copy cost is 3N−floor(N/m). In particular,
no saving occurs until m copies. The optimum is exactly 3−1/m,
and both the attaining integer budgets and the attaining batch
sizes are precisely the multiples of m.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fan

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {m N b g : ℕ} (hm : 3 ≤ m)

theorem numerator : ((lines m).price (by omega)).value {target hm} = 3*m-1 := by
  have := price_exact hm
  omega

theorem rate_exact :
    invariantRate 2 {target hm} = ((3*m-1:ℕ):ℝ)/m := by
  apply le_antisymm
  · have hh := invariantCost_lower 2 {target hm} m
    rw [first_exact hm] at hh
    rwa [le_div_iff₀ (by positivity),mul_comm]
  have hu := ((lines m).price_invariant (by omega)).rate_le (by omega) {target hm}
  rwa [numerator hm] at hu

theorem rate_value :
    invariantRate 2 {target hm} = 3-1/(m:ℝ) := by
  rw [rate_exact hm,Nat.cast_sub (by omega)]
  push_cast
  field_simp

theorem lower_units (hm : 3 ≤ m) (hh : N*(3*m-1) ≤ g*m) :
    3*N ≤ g+N/m := by
  have h₁ : N*(3*m) ≤ g*m+N := by
    rw [Nat.mul_sub,Nat.mul_one] at hh
    omega
  have h₂ : (3*N-g)*m ≤ N := by
    rw [Nat.sub_mul,show 3*N*m = N*(3*m) by ring]
    omega
  have ht := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr h₂
  omega

theorem grouped (N : ℕ) :
    invariantCost 2 {target hm} (m*N) ≤ N*(3*m-1) := by
  have hh := (cost_spec (profile_access _ 2 1 0) {target hm} m).smul N
  rw [← mul_nsmul,← mul_nsmul] at hh
  apply le_trans (cost_le hh)
  change N * invariantCost 2 {target hm} m ≤ _
  rw [first_exact hm]

theorem plain (N : ℕ) : invariantCost 2 {target hm} N ≤ N*3 := by
  rw [← one_exact hm]
  exact cost_le ((starting_run 2 {target hm}).smul N)

theorem every_exact (N : ℕ) : invariantCost 2 {target hm} N + N/m = 3*N := by
  apply le_antisymm _ (lower_units hm (every_lower hm N))
  have hh : invariantCost 2 {target hm} (N%m+m*(N/m)) ≤
      invariantCost 2 {target hm} (N%m) + invariantCost 2 {target hm} (m*(N/m)) :=
    cost_subadd (profile_access _ 2 1 0) _ _ _
  rw [Nat.mod_add_div] at hh
  apply le_trans (Nat.add_le_add_right (hh.trans
    (Nat.add_le_add (plain hm _) (grouped hm _))) _)
  have he : N/m*(3*m-1)+N/m = N/m*(3*m) := by
    rw [← Nat.mul_succ, show (3*m-1).succ = 3*m by omega]
  rw [add_assoc,he]
  apply le_of_eq
  calc
    _ = 3*(N%m+m*(N/m)) := by ring
    _ = _ := by rw [Nat.mod_add_div]

theorem reserve_bound {Z : Multiset (Pool (m+(m+m)))}
    (h : Run (invariantRules (m+(m+m)) 2) (Z+N • {∅}) (Z+N • {{target hm}}) g) :
    invariantCost 2 {target hm} N ≤ g := by
  have hh := invariant_reserve_bound h
  rw [rate_exact hm,← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
  have hl := lower_units hm (show N*(3*m-1) ≤ g*m by exact_mod_cast hh)
  have hu := every_exact hm N
  omega

theorem multiple (h : (g:ℝ) = N*invariantRate 2 {target hm}) : m ∣ N := by
  rw [rate_exact hm,← mul_div_assoc,eq_div_iff (by positivity)] at h
  have hh : g*m = N*(3*m-1) := by exact_mod_cast h
  have he : g*m+N = N*(3*m) := by
    rw [hh,← Nat.mul_succ,show (3*m-1).succ = 3*m by omega]
  refine ⟨3*N-g,?_⟩
  rw [mul_comm,Nat.sub_mul,show 3*N*m = N*(3*m) by ring]
  omega

theorem period (N : ℕ) :
    (invariantCost 2 {target hm} N : ℝ) = N*invariantRate 2 {target hm} ↔ m ∣ N := by
  refine ⟨multiple hm,?_⟩
  rintro ⟨j,rfl⟩
  apply le_antisymm _ (invariantCost_lower _ _ _)
  rw [rate_exact hm,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hh := Nat.mul_le_mul_right m (grouped hm j)
  rw [show j*(3*m-1)*m = m*j*(3*m-1) by ring] at hh
  exact_mod_cast hh

theorem budget (hb : 0 < b) :
    (∃ p : SubmodPrice (m+(m+m)) b, AttainsProfile 2 {target hm} p) ↔ m ∣ b := by
  constructor
  · rintro ⟨p,_,he⟩
    rw [div_eq_iff (by positivity),mul_comm] at he
    exact multiple hm he
  rintro ⟨j,rfl⟩
  let p := (lines m).price (show 0 < m by omega)
  refine ⟨scalePrice p j,?_,?_⟩
  · intro S T h
    exact congrArg (· * j) ((lines m).price_invariant (by omega) _ _ h)
  change ((p.value {target hm}*j:ℕ):ℝ)/(↑(m*j:ℕ)) = _
  rw [rate_exact hm,show p.value {target hm} = 3*m-1 from numerator hm]
  push_cast
  have hj : 0 < j := Nat.pos_of_mul_pos_left hb
  field_simp

theorem first_saving (N : ℕ) :
    invariantCost 2 {target hm} N < N*profileCost 2 {target hm} ↔ m ≤ N := by
  rw [one_exact hm]
  have hh := every_exact hm N
  by_cases h : N < m
  · rw [Nat.div_eq_of_lt h] at hh
    omega
  have hp := Nat.div_pos (le_of_not_gt h) (by omega)
  omega

end QGCT.Gap.Slices.Fan
