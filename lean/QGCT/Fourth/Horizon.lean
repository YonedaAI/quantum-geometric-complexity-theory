module

public import QGCT.Fourth.Sources

/-!
# An explicit failure length for every description in the fourth range
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Fourth

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First
open QGCT.Transit (Edit Forbidden marks bans prevents limited)
variable {d : Desc} {r : Entry} {i n t : ℕ}
open QGCT.Transit (observed)
variable {c : SCfg} {x y o : List ℕ} {b : Option ℕ} {a e : Entry}

open QGCT.Transit (State Source origin pool)
open QGCT.Catalog.Split (Name sample span sample_length sample_sat)
set_option exponentiation.threshold 500

theorem few_states (hi : i+1 < 2^397) : Fintype.card (State (descAt i)) ≤ 60 := by
  have hw : (Ladner.word i).length ≤ 396 := by
    by_contra! hn
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans (Ladner.two_pow_length_word_le i))
  have hp : 34*(pool (descAt i)).card ≤ (Ladner.word i).length+58 := pool_size _
  rw [Transit.states]
  omega

theorem saturation (h : Matches sat 4 i) {m : ℕ} (hm : 60 ≤ m) :
    60*(m+2) ≤ Ladner.clock i m := by
  have hp : 2 ≤ i := by
    have := first_gap (restrict sat 4 h (by decide : 2 ≤ 4))
    have := Ladner.length_word_lt i
    omega
  exact le_trans (show 60*(m+2) ≤ (2*m+2)^2 by nlinarith)
    (Nat.pow_le_pow_right (by omega) hp)

theorem fails_small (hi : i+1 < 2^397) : ¬ Matches sat 5862 i := by
  intro h
  have hh := restrict sat 5862 h (by decide : 4 ≤ 5862)
  have hs := few_states hi
  have he : span 364 0 = 5862 := by decide
  have ht := (Nat.mul_le_mul_right (span 364 0+2) hs).trans
    (saturation hh (by decide))
  have hl := Transit.saturated h (divide hi hh) he.le ht
  have hx : Transit.Reader.untimed 60 < 2^364 := by decide
  exact hx.not_ge (hl.trans (Transit.Reader.mono hs))

theorem finite_catalog (hi : i+1 < 2^397) :
    ∃ x : List Bool, x.length ≤ 5862 ∧
      ¬ (pIndexed (i,x) = true ↔ cnfDecoder.decode x ∈ SAT) := by
  by_contra! h
  apply fails_small hi
  intro x hx
  rw [sat_language]
  exact h x hx

theorem lower : 2^397 ≤ cutoff sat 5862 := by
  obtain ⟨i,hi⟩ := at_cutoff sat 5862
  exact le_trans (le_of_not_gt fun h => fails_small (i:=i.val) h hi) i.isLt

theorem explicit (K : Type*) [Field K] (n : ℕ) (hn : cutoff sat 5862 ≤ n) :
    4 ≤ (grid sat n n K).rank :=
  rank_four K (through_four.trans_le lower) hn ((by decide : 5862 ≤ 2^397).trans (lower.trans hn))
end QGCT.Fourth
