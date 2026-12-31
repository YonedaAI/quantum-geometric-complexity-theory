-- `make block-examples` builds Five from verification/supplement/Five.lean.
import Five
import QGCT.Deletion.Calibration

/-!
# What happens after the five-bit test?

A contiguous block of uniformly random bits is enough. We can choose
the rest of the input as a function of the block. Density is over the
block, so the map assembling the complete input need not be injective.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace YonedaAI.Examples

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First QGCT.Deletion QGCT.AfterRelease

/-- Surround a word by arbitrary bits, even adaptively. Any run of
three zeros in the word forces an empty clause in the whole formula. -/
theorem sparse_block (wrap : Word → Word) (keep : ∀ x, ∃ u v, wrap x = u ++ x ++ v)
    (n : ℕ) :
    density (fun x => wrap x ∈ sat.language) n ≤ (7/8 : ℝ)^(n/3) := by
  have hw (x : Word) (h : wrap x ∈ sat.language) : Windows allowed3 x := by
    obtain ⟨u,v,hr⟩ := keep x
    intro l z r eq
    apply excludes3 (wrap x) h (u ++ l) z (r ++ v)
    rw [hr,eq]
    simp only [List.append_assoc]
  convert pattern_density hw QGCT.Deletion.three n using 2
  norm_num

/-- On any such family the accepting fraction estimates the error rate,
uniformly over an arbitrary preprocessing function and decision rule. -/
theorem error_rate {Color : Type*} (pre : Word → Color) (answer : Color → Prop)
    (wrap : Word → Word) (keep : ∀ x, ∃ u v, wrap x = u ++ x ++ v) (n : ℕ) :
    |density (fun x => answer (pre (wrap x))) n -
      density (fun x => ¬ (answer (pre (wrap x)) ↔ wrap x ∈ sat.language)) n|
        ≤ (7/8 : ℝ)^(n/3) := by
  apply le_trans _ (sparse_block wrap keep n)
  apply discrepancy
  intro x hx
  simp [hx]

/-- Both possible middle bits lead the program to accept, regardless of
any continuation. This uses the actual clock of the published program. -/
theorem fixed_prefix (b : Bool) (t : Word) :
    pIndexed (Ladner.index fivePacked, true :: b :: true :: t) = true := by
  let i := Ladner.index fivePacked
  let w := true :: b :: true :: t
  have hi : 3 ≤ i := by
    have hb := Ladner.length_word_lt i
    unfold i at hb
    rw [Ladner.word_index,five_size] at hb
    omega
  have ht : 3 ≤ Ladner.clock i w.length := by
    exact le_trans (show 3 ≤ (2*w.length+2)^3 from
      le_trans (by decide : 3 ≤ 2^3) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_right (by omega) hi)
  have hh : ((stepOut fiveTable (w.map eBit))^[3] (init fiveTable,[])).1.state = none := by
    cases b <;> rfl
  obtain ⟨r,he⟩ : ∃ r, Ladner.clock i w.length = r+3 := ⟨_,(Nat.sub_add_cancel ht).symm⟩
  change pIndexed (i,w) = true
  rw [matching_bit, he, five_decoded, Accepts, simulate, Function.iterate_add_apply,
    Function.iterate_fixed (stepOut_of_state_eq_none hh _) r]
  cases b <;> rfl

theorem six_bit_failure (b c : Bool) (t : Word) :
    let x := true :: b :: true :: c :: false :: false :: t
    pIndexed (Ladner.index fivePacked,x) = true ∧ x ∉ sat.language := by
  refine ⟨fixed_prefix _ _, ?_⟩
  rw [sat_language]
  rintro ⟨τ,h⟩
  simp only [cnfDecoder, Decoder.list, frames_cons, undelimit, dropDelimited, List.map_cons,
    List.map_nil, frames_nil] at h
  simp [Logic.PL.CNF.eval, Logic.PL.Clause.eval] at h

/-- Among extensions of either accepting three-bit prefix,
the fraction of mistakes approaches one exponentially quickly. -/
theorem prefix_mistakes (b : Bool) (n : ℕ) :
    1 - (7/8 : ℝ)^(n/3) ≤ density (fun t =>
      ¬ (pIndexed (Ladner.index fivePacked,true :: b :: true :: t) = true ↔
        (true :: b :: true :: t) ∈ sat.language)) n := by
  simp only [fixed_prefix, true_iff]
  rw [density_compl (fun t => (true :: b :: true :: t) ∈ sat.language)]
  exact sub_le_sub_left (sparse_block (fun t => true :: b :: true :: t)
    (fun x => ⟨[true,b,true], [], by simp⟩) n) 1

#print axioms error_rate
#print axioms six_bit_failure
#print axioms prefix_mistakes

end YonedaAI.Examples
