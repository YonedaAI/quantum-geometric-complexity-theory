module

public import QGCT.Masking.WitnessCounting

/-!
# One-of-two and two-of-four translated-moment examples

With one witness bit only the true witness is active. With two bits
the all-false witness is disabled, leaving three eligible witnesses.
In both cases the hard lower bound prices the least circuit size
among all verifiers with the stated threshold.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.BooleanSemantics
open Cslib.Circuits.Boolean (interpretation)

def singleSelector : BooleanFunction 1 := fun x => x 0
def tripleSelector : BooleanFunction 2 := fun x => x 0 || x 1

theorem eligible_single : (eligible singleSelector).card = 1 := by decide
theorem eligible_triple : (eligible tripleSelector).card = 3 := by decide

theorem checkerBudget_single (m k : ℕ) :
    checkerBudget m k singleSelector = evalCost (m+1) k + 1 := by
  have hc : complexity interpretation (single singleSelector) = 0 := firstBit_complexity 0
  rw [checkerBudget,hc,zero_add]

theorem checkerBudget_triple (m k : ℕ) :
    checkerBudget m (3*k) tripleSelector ≤ evalCost (m+2) (3*k) + 2 := by
  have hc (i : Fin 2) : Synthesis interpretation (inputs 2) {fun x => x i} 0 :=
    Synthesis.of_mem ⟨i,rfl⟩
  have ht : complexity interpretation (single tripleSelector) ≤ 1 :=
    ((hc 0).or (hc 1)).complexity_le
  unfold checkerBudget
  omega

/-- Number of ordinary input bits for the existential construction. -/
abbrev oneWidth (m k : ℕ) := k * (m+1) + m

/-- Number of ordinary input bits for the two-out-of-four construction. -/
abbrev twoWidth (m k : ℕ) := (3*k) * (m+2) + m

variable {m : ℕ}

theorem many_one_of_two (hm : 0 < m) (k : ℕ) :
    ∃ v : BooleanFunction (oneWidth m k + 1),
      complexity interpretation (single v) ≤ evalCost (m+1) k + 1 ∧
      2 ^ (2 ^ m) ≤ {f : BooleanFunction (oneWidth m k) |
        MatchedDecision (oneWidth m k) 1 1 k k v f}.ncard := by
  rw [← checkerBudget_single]
  exact many_matched_decisions (a := singleSelector) hm le_rfl
    eligible_single.ge (by simp [eligible_single])

theorem many_two_of_four (hm : 0 < m) (k : ℕ) :
    ∃ v : BooleanFunction (twoWidth m k + 2),
      complexity interpretation (single v) ≤ evalCost (m+2) (3*k) + 2 ∧
      2 ^ (2 ^ m) ≤ {f : BooleanFunction (twoWidth m k) |
        MatchedDecision (twoWidth m k) 2 2 (3*k) k v f}.ncard := by
  obtain ⟨v,hv,hc⟩ := many_matched_decisions (a := tripleSelector) (t := 2) (D := 3*k) (k := k)
    hm (by decide) (by rw [eligible_triple]; decide) (by rw [eligible_triple])
  exact ⟨v,hv.trans (checkerBudget_triple m k),hc⟩

theorem exists_one_of_two (hm : 8 ≤ m) (k : ℕ) :
    ∃ u v : BooleanFunction (oneWidth m k + 1),
      (∀ x : BitString (oneWidth m k), u (Fin.append x (fun _ => false)) = false ∧
        v (Fin.append x (fun _ => false)) = false) ∧
      SampleAgreement u v k ∧
      SampleAgreement (decision (oneWidth m k) 1 1 u) (decision (oneWidth m k) 1 1 v) k ∧
      complexity interpretation (single v) ≤ evalCost (m+1) k + 1 ∧
      2 ^ m / (4*m) ≤ 2 * witnessCost 1 1 (decision (oneWidth m k) 1 1 u) + 12 := by
  obtain ⟨u,v,hu,hv,hmatch,hd,hc,hl⟩ := exists_threshold_pair (a := singleSelector)
    (t := 1) (D := k) (k := k) hm le_rfl eligible_single.ge (by simp [eligible_single])
  have hn : (fun _ => false) ∉ eligible singleSelector := by decide
  exact ⟨u,v,fun x => ⟨hu x _ hn,hv x _ hn⟩,hmatch.samples,hd,
    hc.trans_eq (checkerBudget_single m k),hl⟩

theorem exists_two_of_four (hm : 8 ≤ m) (k : ℕ) :
    ∃ u v : BooleanFunction (twoWidth m k + 2),
      (∀ x : BitString (twoWidth m k), u (Fin.append x (fun _ => false)) = false ∧
        v (Fin.append x (fun _ => false)) = false) ∧
      SampleAgreement u v (3*k) ∧
      SampleAgreement (decision (twoWidth m k) 2 2 u) (decision (twoWidth m k) 2 2 v) k ∧
      complexity interpretation (single v) ≤ evalCost (m+2) (3*k) + 2 ∧
      2 ^ m / (4*m) ≤ 4 * witnessCost 2 2 (decision (twoWidth m k) 2 2 u) + 30 := by
  obtain ⟨u,v,hu,hv,hmatch,hd,hc,hl⟩ := exists_threshold_pair (a := tripleSelector)
    (t := 2) (D := 3*k) (k := k) hm (by decide) (by rw [eligible_triple]; decide)
    (by rw [eligible_triple])
  have hn : (fun _ => false) ∉ eligible tripleSelector := by decide
  exact ⟨u,v,fun x => ⟨hu x _ hn,hv x _ hn⟩,hmatch.samples,hd,
    hc.trans (checkerBudget_triple m k),hl⟩

end QGCT.Masking
