module

public import QGCT.Quantum.SatDensityBase

/-!
# The exact slack for cutting one binary variable name

A genuine cut introduces a second unit cost of eleven. At most seven more
units are lost to rounding the left block down to a whole number of bits.
If the next whole name fits and leaves less than eleven units, the cut can
instead be made immediately after it. Collisions in a block can only help.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical

namespace QGCT.Quantum.SatEntropy

private theorem repair_same (n : ℕ) (S : Finset ℕ) : Repair n S S := by
  refine ⟨0,Nat.zero_le _,0,mem_insert_self _ _,0,mem_insert_self _ _,subset_insert _ _,?_⟩
  intro x hx
  simp [hx]

private theorem repair_insert {m n : ℕ} {S T : Finset ℕ}
    (h : Repair m S T) (hm : m ≤ n) (v : ℕ) : Repair n (insert v S) (insert v T) := by
  obtain ⟨k,hk,a,ha,b,hb,hs,ht⟩ := h
  have hsub := insert_subset_insert 0 (subset_insert v T)
  refine ⟨k,hk.trans hm,a,hsub ha,b,hsub hb,?_,?_⟩
  · rw [Finset.insert_comm (a + 2^k*b) v]
    exact insert_subset_insert v hs
  rw [Finset.insert_comm b v,Finset.insert_comm a v,Finset.insert_comm 1 v,
    Finset.insert_comm 0 v]
  exact insert_subset_insert v ht

private theorem repair_cut {n k a b v : ℕ} (S : Finset ℕ)
    (hk : k ≤ n) (hv : a + 2^k*b = v) :
    Repair n (insert v S) ({a} ∪ insert b S) := by
  rw [singleton_union]
  refine ⟨k,hk,a,by simp,b,by simp,?_,?_⟩
  · rw [hv]
    exact insert_subset_insert v ((subset_insert b S).trans (subset_insert a _))
  exact (insert_subset_insert a (insert_subset_insert b (subset_insert v S))).trans
    ((subset_insert 1 _).trans (subset_insert 0 _))

private theorem weight_insert_le (v : ℕ) (S : Finset ℕ) :
    weightOf (insert v S) ≤ unitCost v + weightOf S := by
  by_cases hv : v ∈ S
  · rw [insert_eq_of_mem hv]
    exact Nat.le_add_left _ _
  unfold weightOf
  exact (sum_insert hv).le

/-- A single cut with eighteen units of slack works for every set of names. -/
theorem split_budget_sharp {A B : ℕ} {S : Finset ℕ}
    (ha : 11 ≤ A) (hb : 11 ≤ B) (hs : weightOf S + 18 ≤ A + B) :
    ∃ U V : Finset ℕ, weightOf U ≤ A ∧ weightOf V ≤ B ∧ Repair (A+B) S (U ∪ V) := by
  induction S using Finset.induction_on generalizing A with
  | empty =>
    refine ⟨∅,∅,by simp [weightOf],?_,by rw [empty_union]; exact repair_same _ _⟩
    rw [weightOf,sum_empty]
    exact (Nat.zero_le 11).trans hb
  | @insert v S hv ih =>
    have he : weightOf (insert v S) = unitCost v + weightOf S := sum_insert hv
    rw [he] at hs
    by_cases hfit : unitCost v + 11 ≤ A
    · obtain ⟨U,V,hU,hV,hR⟩ := ih (A := A - unitCost v) (by omega) (by omega)
      refine ⟨insert v U,V,(weight_insert_le v U).trans (by omega),hV,?_⟩
      rw [insert_union]
      exact repair_insert hR (by omega) v
    by_cases hwhole : unitCost v ≤ A
    · refine ⟨{v},S,by simpa [weightOf] using hwhole,by omega,?_⟩
      rw [singleton_union]
      exact repair_same _ _
    let k := (A-11)/8
    have hk : 8*k + 11 ≤ A ∧ A ≤ 8*k + 18 := by unfold k; omega
    have hvk : k ≤ v.size := by unfold unitCost at hwhole; omega
    have hp : 0 < 2^k := by positivity
    have hl : (v % 2^k).size ≤ k := Nat.size_le.mpr (Nat.mod_lt _ hp)
    have hr : (v / 2^k).size ≤ v.size - k := by
      apply Nat.size_le.mpr
      rw [Nat.div_lt_iff_lt_mul hp,←pow_add,Nat.sub_add_cancel hvk]
      exact Nat.size_le.mp le_rfl
    refine ⟨{v % 2^k},insert (v / 2^k) S,?_,?_,repair_cut S (by omega) (Nat.mod_add_div v _)⟩
    · rw [weightOf,sum_singleton]
      unfold unitCost
      omega
    apply (weight_insert_le _ _).trans
    unfold unitCost at hs ⊢
    omega

theorem split_budget {A B : ℕ} {S : Finset ℕ}
    (ha : 11 ≤ A) (hb : 11 ≤ B) (hs : weightOf S + 32 ≤ A + B) :
    ∃ U V : Finset ℕ, weightOf U ≤ A ∧ weightOf V ≤ B ∧ Repair (A+B) S (U ∪ V) :=
  split_budget_sharp ha hb (by omega)

private theorem zero_of_small {S : Finset ℕ} (hs : weightOf S ≤ 18) {v : ℕ}
    (hv : v ∈ S) : v = 0 := by
  have hh := (single_le_sum (f := unitCost) (fun _ _ => Nat.zero_le _) hv).trans hs
  unfold unitCost at hh
  have hv' : v < 2^0 := Nat.size_le.mp (by omega)
  omega

/-- The exact additive threshold. With two budgets of eighteen the
original unit name one fits with seventeen units to spare, but neither
block can contain any nonzero part of it. -/
theorem split_budget_iff (r : ℕ) :
    (∀ (A B : ℕ) (S : Finset ℕ), 11 ≤ A → 11 ≤ B → weightOf S + r ≤ A + B →
      ∃ U V : Finset ℕ, weightOf U ≤ A ∧ weightOf V ≤ B ∧ Repair (A+B) S (U ∪ V)) ↔
    18 ≤ r := by
  constructor
  · intro h
    by_contra! hr
    have hw : weightOf {1} = 19 := by rw [weightOf,sum_singleton]; rfl
    obtain ⟨U,V,hU,hV,k,_,a,ha,b,hb,hs,_⟩ := h 18 18 {1} (by decide) (by decide) (by omega)
    have hz {v : ℕ} (hv : v ∈ insert 0 (U ∪ V)) : v = 0 := by
      rcases mem_insert.mp hv with he|hm
      · exact he
      exact (mem_union.mp hm).elim (zero_of_small hU) (zero_of_small hV)
    have he := hs (mem_singleton_self 1)
    rw [hz ha,hz hb,mul_zero,add_zero] at he
    exact one_ne_zero (hz he)
  intro hr A B S ha hb hs
  exact split_budget_sharp ha hb (by omega)

end QGCT.Quantum.SatEntropy
