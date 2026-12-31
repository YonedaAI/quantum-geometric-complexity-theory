module

public import QGCT.Masking.WitnessMask

/-!
# Minimum verifier bounds for the polynomial family

A concrete masked verifier gives the upper bound. For the lower
bound we enumerate the witnesses of an arbitrary competing verifier
and pin the polynomial coefficients to zero. The threshold cost is
charged only once.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.BooleanSemantics
open Cslib.Circuits.Boolean (interpretation)

variable {p m b D t : ℕ}

theorem complexity_zero_prefix (p : ℕ) (u : BooleanFunction (p+m)) :
    complexity interpretation (single (fun x : BitString m => u (Fin.append (fun _ => false) x))) ≤
      complexity interpretation (single u) + 1 := by
  obtain ⟨c,hc,hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single u)
  let z (i : Fin (p+m)) (x : BitString m) := Fin.append (fun _ : Fin p => false) x i
  have hz (i : Fin (p+m)) : z i ∈ inputs m ∪ ({fun _ => false} : Set (BooleanFunction m)) := by
    cases i using Fin.addCases with
    | left j => exact Set.mem_union_right _ (funext fun x => Fin.append_left _ _ _)
    | right j => exact Set.mem_union_left _ ⟨j,funext fun x => (Fin.append_right _ _ _).symm⟩
  have ht : {fun x : BitString m => u (Fin.append (fun _ => false) x)} ⊆
      Set.range (fun j x => c.eval interpretation (fun i => z i x) j) :=
    Set.singleton_subset_iff.mpr ⟨0,funext fun x => congrFun (hc _) 0⟩
  have he := (Synthesis.const (s := inputs m) false).trans
    ((Synthesis.circuit (I := interpretation) c z hz).mono .rfl ht le_rfl)
  simpa only [hs,Nat.add_comm] using he.complexity_le

/-- An easy checker evaluates a polynomial, tests eligibility, and
conjoins the two results. -/
def checkerBudget (m D : ℕ) (a : BooleanFunction b) :=
  complexity interpretation (single a) + evalCost (m+b) D + 1

variable [NeZero (m+b)]

theorem checker_cost_le (D : ℕ) (a : BooleanFunction b) (f : BooleanFunction m) :
    complexity interpretation (single (checker D a f)) ≤
      complexity interpretation (single a) +
      complexity interpretation (single (table (m+b) D (f ∘ front m b))) + 1 := by
  unfold checker
  apply (Boolean.complexity_and_le _ _).trans
  refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _
  · exact complexity_select a (Fin.natAdd (width m b D))
  · exact complexity_select _ (Fin.cast (Nat.add_assoc (D*(m+b)) m b).symm)

theorem checker_easy (D : ℕ) (a : BooleanFunction b) :
    complexity interpretation (single (checker D a (fun _ : BitString m => false))) ≤
      checkerBudget m D a := by
  apply (checker_cost_le _ _ _).trans
  exact Nat.add_le_add_right (Nat.add_le_add_left (table_easy (m := m+b) D) _) _

theorem checker_cost (D : ℕ) (a : BooleanFunction b) (f : BooleanFunction m) :
    complexity interpretation (single (checker D a f)) ≤
      complexity interpretation (single f) + checkerBudget m D a + 4 := by
  apply (checker_cost_le _ _ _).trans
  have hx := complexity_masked_le (wordBasis (m+b)) 0 D (f ∘ front m b)
  have hf : complexity interpretation (single (f ∘ front m b)) ≤
      complexity interpretation (single f) := complexity_select f (Fin.castAdd b)
  unfold checkerBudget table
  omega

theorem checker_witness_upper (D t : ℕ) (a : BooleanFunction b) (f : BooleanFunction m) :
    witnessCost b t (decision (width m b D) b t (checker D a f)) ≤
      complexity interpretation (single f) + checkerBudget m D a + 4 :=
  (witnessCost_le rfl).trans (checker_cost D a f)

theorem checker_decision_lower (D : ℕ) {a : BooleanFunction b} (ht : 1 ≤ t)
    (ha : t ≤ (eligible a).card) (f : BooleanFunction m) :
    complexity interpretation (single f) ≤
      complexity interpretation (single (decision (width m b D) b t (checker D a f))) + 1 := by
  have hh := complexity_zero_prefix (m := m) (D*(m+b)) (decision (width m b D) b t (checker D a f))
  simpa only [checker_decision_zero D ht ha] using hh

/-- The minimum ranges over all verifiers with the same number of
witness bits and the same threshold. -/
theorem checker_witness_lower (D : ℕ) {a : BooleanFunction b} (ht : 1 ≤ t)
    (ha : t ≤ (eligible a).card) (f : BooleanFunction m) :
    complexity interpretation (single f) ≤
      enumerationCost b (witnessCost b t (decision (width m b D) b t (checker D a f))) + 1 := by
  have hb : t ≤ 2 ^ b := ha.trans (by simpa [BitString] using card_le_univ (eligible a))
  exact (checker_decision_lower D ht ha f).trans
    (Nat.add_le_add_right (complexity_le_witnessCost ht hb _) _)

theorem checker_hard (D : ℕ) {a : BooleanFunction b} (ht : 1 ≤ t)
    (ha : t ≤ (eligible a).card) {f : BooleanFunction m} (hf : f ∈ hardBases m) :
    2 ^ m / (4*m) ≤
      enumerationCost b (witnessCost b t (decision (width m b D) b t (checker D a f))) :=
  Nat.le_of_lt_succ ((hard_base_cost hf).trans_le (checker_witness_lower D ht ha f))

end QGCT.Masking
