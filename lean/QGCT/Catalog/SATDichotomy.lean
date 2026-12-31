module

public import QGCT.Catalog.SATFilter

/-!
# Exact criterion for exhausting the local product budget

For arbitrary length scales, a single row can pay for all SAT
slices exactly when the scale dominates the squared length up to a
constant. The remaining condition is precisely the original uniform
decision question.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open Lookup (cap)

variable (ρ : ℕ → ℕ) {c : ℕ}

def Quadratic := ∃ C : ℕ, ∀ n : ℕ, n^2 ≤ C*(ρ n+1)

theorem cap_bound (n : ℕ) : cap n ≤ 3*(n^2+1) := by
  cases n with
  | zero => decide
  | succ n =>
    unfold cap
    rw [max_eq_right (by omega : 1 ≤ n+1)]
    nlinarith

theorem paid (h : ∀ n, n^2 ≤ c*(ρ n+1)) (n : ℕ) :
    price sat.language n ≤ 3*(c+1)*(ρ n+1) := by
  calc
    _ ≤ 3*(n^2+1) := (ceiling _ n).trans (cap_bound n)
    _ ≤ 3*(c*(ρ n+1)+(ρ n+1)) := Nat.mul_le_mul_left _ (Nat.add_le_add (h n) (by omega))
    _ = _ := by ring

theorem fund_iff : (∃ c, ∀ m, Funded ρ c m) ↔ Quadratic ρ := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨440^2 + 128*c,fun n => ?_⟩
    by_cases hn : 440 ≤ n
    · calc
        _ ≤ (2*(n-219))^2 := Nat.pow_le_pow_left (by omega) _
        _ = 4*(n-219)^2 := by ring
        _ ≤ 4*(32*(c*(ρ n+1))) := Nat.mul_le_mul_left _
          ((sat_window n).1.trans (Nat.mul_le_mul_left _ (hc n n le_rfl)))
        _ = 128*c*(ρ n+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    exact (Nat.pow_le_pow_left (le_of_not_ge hn) 2).trans
      ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  rintro ⟨c,hc⟩
  exact ⟨3*(c+1),fun _ n _ => paid ρ hc n⟩

theorem saturation_of_quadratic (hq : Quadratic ρ) :
    ∃ c₀, ∀ c ≥ c₀, ∀ m, Pass ρ c m ↔ Fits sat c m := by
  obtain ⟨c₀,hc⟩ := (fund_iff ρ).mpr hq
  refine ⟨c₀,fun c h m => ?_⟩
  rw [pass_iff]
  exact and_iff_left ((reserve_le ρ).mp (((reserve_le ρ).mpr (hc m)).trans h))

theorem bounded_iff :
    (∃ c, ∀ m, threshold ρ m ≤ c) ↔ sat.language ∈ P encBits ∧ Quadratic ρ := by
  constructor
  · rintro ⟨c,hc⟩
    have hu (m : ℕ) := (pass_iff ρ).mp ((threshold_le ρ).mp (hc m))
    exact ⟨(polynomial sat).mpr ⟨c,fun m => (hu m).1⟩,
      (fund_iff ρ).mp ⟨c,fun m => (hu m).2⟩⟩
  rintro ⟨hp,hq⟩
  obtain ⟨c,hc⟩ := (polynomial sat).mp hp
  obtain ⟨b,hb⟩ := saturation_of_quadratic ρ hq
  exact ⟨max b c,fun m => (threshold_le ρ).mpr
    ((hb _ (le_max_left _ _) _).mpr (more _ _ _ (le_max_right _ _) (hc m)))⟩

end QGCT.Catalog.Split
