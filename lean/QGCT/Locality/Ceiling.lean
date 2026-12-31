module

public import QGCT.Locality.Growth

/-!
# The universal row-local price ceiling with no diminishing returns assumption
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

open Filter

def Rate (k : ℕ) : ℝ := k / ((Nat.log 2 k:ℝ)+1)

theorem rate_lower (hk : 1 ≤ k) : 1 ≤ Rate k := by
  have he := (Nat.log_lt_of_lt_pow (by omega : k ≠ 0) (Nat.lt_two_pow_self (n := k)))
  rw [Rate,one_le_div (by positivity)]
  exact_mod_cast Nat.succ_le_of_lt he

theorem rate_upper (k : ℕ) : Rate k ≤ k :=
  div_le_self (by positivity) (by simp)

theorem ceiling :
    ∀ᶠ k : ℕ in atTop, ∀ {n : ℕ} {I : Type*} [Fintype I] (p : Model n I) (J : Finset I),
      (∀ i ∈ J, (p.row i).points.card ≤ k) →
      ∀ {S : Pool n}, inputs n ⊆ S → ∀ f : BooleanFunction n,
        p.total J S f ≤ 46*n + 4440 * Rate k := by
  obtain ⟨r₀,h₀⟩ := eventually_atTop.mp mass_budget
  filter_upwards [eventually_ge_atTop (4^r₀)] with k hk n I inst p J hJ S hs f
  have hp : 0 < k := lt_of_lt_of_le (by positivity) hk
  let r := Nat.log 4 k + 1
  have hr : r₀ ≤ r := (Nat.le_log_of_pow_le (by decide : 1 < 4) hk).trans (Nat.le_succ _)
  obtain ⟨hc,hh,ht⟩ := height hp
  have hf := four n r (h₀ r hr n) p J (fun i hi => (hJ i hi).trans hc) hs f
  have hx : (4:ℝ)^r ≤ 4*k := by exact_mod_cast hh
  have hu : (Nat.log 2 k:ℝ)+1 ≤ 2*((r:ℝ)+1) := by exact_mod_cast ht
  by_cases hz : p.total J S f ≤ 46*n
  · exact hz.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (by unfold Rate; positivity)))
  rw [Rate,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  have hb := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (le_of_not_ge hz))
  linarith only [hb,hf,hx]

theorem all_widths :
    ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ {n : ℕ} {I : Type*} [Fintype I] (p : Model n I) (J : Finset I),
      (∀ i ∈ J, (p.row i).points.card ≤ k) →
      ∀ {S : Pool n}, inputs n ⊆ S → ∀ f : BooleanFunction n,
        p.total J S f ≤ 46*n + C * Rate k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ceiling
  refine ⟨4440*(N+1),?_⟩
  intro k hk n I inst p J hJ S hs f
  have hh := hN (max N k) (le_max_left _ _) p J
    (fun i hi => (hJ i hi).trans (le_max_right _ _)) hs f
  have he := rate_lower hk
  push_cast
  apply hh.trans
  rcases le_total k N with h|h
  · rw [max_eq_left h]
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N : (0:ℝ) ≤ N),rate_upper N]
  rw [max_eq_right h]
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

end QGCT.Locality
