module

public import QGCT.First.Decoding

/-!
# A finite additive obstruction for the indexed machine catalog
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.First

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix

def expense (d : Desc) := ∑ r ∈ d.table.toFinset, fee r

theorem list_fee (l : List Entry) :
    ∑ r ∈ l.toFinset, fee r ≤ (l.map fee).sum := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : r ∈ l.toFinset
    · rw [insert_eq_of_mem h]
      omega
    rw [sum_insert (by assumption)]
    omega

theorem total_fee (w : Bits) :
    4 * expense (decodeDesc (undelimit w)) ≤ w.length := by
  let a := undelimit w
  let b := dropDelimited (dropDelimited a)
  have hr : (decodeDesc a).table = (frames b).map row := rfl
  have hc := list_fee (decodeDesc a).table
  rw [hr,List.map_map] at hc
  have hh : ((frames b).map (fee ∘ row)).sum ≤ ((frames b).map List.length).sum :=
    List.sum_le_sum fun u _ => row_size u
  have h1 := sizes b
  have h2 : b.length ≤ a.length :=
    (Turing.MultiTapeTM.length_dropDelimited_le _).trans (Turing.MultiTapeTM.length_dropDelimited_le _)
  have h3 : 2*a.length ≤ w.length :=
    (Nat.le_add_right _ _).trans (length_undelimit_add_dropDelimited_le w)
  change 4 * expense (decodeDesc a) ≤ _
  unfold expense
  rw [hr]
  apply le_trans (Nat.mul_le_mul_left 4 hc)
  omega

theorem budget {b i : ℕ} (h : i+1 < 2^(b+1)) :
    4*expense (descAt i) ≤ b := by
  have hw : (Ladner.word i).length ≤ b := by
    by_contra! hn
    exact h.not_ge ((Nat.pow_le_pow_right (by decide) hn).trans (Ladner.two_pow_length_word_le i))
  exact (total_fee _).trans hw

theorem pay_two {d : Desc} {a b : Entry}
    (ha : a ∈ d.table) (hb : b ∈ d.table) (hab : a ≠ b) :
    fee a + fee b ≤ expense d := by
  have h : ({a,b} : Finset Entry) ⊆ d.table.toFinset := by simp [Finset.subset_iff,ha,hb]
  simpa [hab,expense] using (sum_le_sum_of_subset_of_nonneg (f:=fee) h (by intros; omega))

theorem pay_three {d : Desc} {a b c : Entry}
    (ha : a ∈ d.table) (hb : b ∈ d.table) (hc : c ∈ d.table)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    fee a + fee b + fee c ≤ expense d := by
  have h : ({a,b,c} : Finset Entry) ⊆ d.table.toFinset := by simp [Finset.subset_iff,ha,hb,hc]
  simpa [hab,hac,hbc,expense,add_assoc] using
    (sum_le_sum_of_subset_of_nonneg (f:=fee) h (by intros; omega))

theorem pay_four {d : Desc} {a b c e : Entry}
    (ha : a ∈ d.table) (hb : b ∈ d.table) (hc : c ∈ d.table) (he : e ∈ d.table)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) :
    fee a + fee b + fee c + fee e ≤ expense d := by
  have h : ({e,a,b,c} : Finset Entry) ⊆ d.table.toFinset := by simp [Finset.subset_iff,ha,hb,hc,he]
  rw [add_comm]
  simpa [hab,hac,hbc,hea,heb,hec,expense,add_assoc] using
    (sum_le_sum_of_subset_of_nonneg (f:=fee) h (by intros; omega))
end QGCT.First
