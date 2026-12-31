module

public import QGCT.Quantum.PinCutRatio
public import QGCT.Quantum.TripodFactor

/-!
# Counting three-reader configurations inside bounded regions

A gate receiving a direct reader and a two-reader merge costs one extra unit in the weighted slot estimate. Unless all of its users are reserved gates, its output fills an inner slot to cancel that expense.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

abbrev inner (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :=
  Escape.layer A k t \ dry A

def triples (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :=
  (inner A k t).filter fun g =>
    (slots C (directSet A) g).Nonempty ∧ (slots C (doubles A k t) g).Nonempty

def terminals (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :=
  (triples A k t).filter fun g => users C g ⊆ reserved A

lemma double_out (hg : g ∈ doubles A k t) : g ∉ reserved A :=
  outside (layer_sub (mem_filter.mp hg).1)

lemma slot_pair (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (g : Fin C.size) :
    (slots C (directSet A) g).card + (slots C (doubles A k t) g).card ≤ 2 := by
  have hd : Disjoint (slots C (directSet A) g) (slots C (doubles A k t) g) :=
    disjoint_left.mpr fun _ h e => double_out (mem_filter.mp e).1
      (mem_union_left _ (mem_filter.mp h).1)
  rw [← card_union_of_disjoint hd,slots,slots,← filter_union]
  exact slot_bound _ _

lemma triple_not_double (hg : g ∈ triples A k t) : g ∉ doubles A k t := by
  intro hd
  have := (mem_filter.mp hd).2
  have := card_pos.mpr (mem_filter.mp hg).2.2
  have := slot_pair A k t g
  omega

lemma weight (hg : g ∈ inner A k t) :
    2*(slots C (directSet A) g).card+(slots C (doubles A k t) g).card ≤
    2+2*(if g ∈ doubles A k t then 1 else 0)+(if g ∈ triples A k t then 1 else 0) := by
  have := slot_pair A k t g
  have hd : g ∈ doubles A k t ↔ 1 < (slots C (directSet A) g).card :=
    mem_filter.trans (and_iff_right (mem_sdiff.mp hg).1)
  have ht : g ∈ triples A k t ↔
      0 < (slots C (directSet A) g).card ∧ 0 < (slots C (doubles A k t) g).card := by
    simp only [triples,mem_filter,hg,true_and,card_pos]
  rw [ite_cond_congr (propext hd),ite_cond_congr (propext ht)]
  split_ifs <;> omega

include f

lemma double_forward (hg : g ∈ doubles A k t) : ∃ r ∈ inner A k t, Feeds C g r := by
  obtain ⟨r,hr,er⟩ := Reclaim.forward_both f (double_merge hg)
  exact wet ⟨r,stays (mem_filter.mp hg).1 er (mem_compl.mp hr),er⟩

lemma weighted (k t : ℕ) :
    2*(remainder A k t (directSet A)).card+(doubles A k t).card ≤
    2*(inner A k t).card+2*(doubles A k t).card+(triples A k t).card := by
  let I := inner A k t
  let D := directSet A
  let M := doubles A k t
  let T := triples A k t
  have ht (X : Finset (Fin C.size)) : (I.filter fun g => g ∈ X).card ≤ X.card :=
    card_le_card fun _ e => (mem_filter.mp e).2
  have hd : (remainder A k t D).card ≤ ∑ g ∈ I, (slots C D g).card := by
    refine (occupy _ _ (fun g hg => wet (inner_forward f
      (show D ⊆ reserved A from subset_union_left) g hg))).trans (sum_le_sum fun g _ => ?_)
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  have hm : M.card ≤ ∑ g ∈ I, (slots C M g).card := occupy _ _ fun _ => double_forward f
  have h := sum_le_sum (s:=I) fun _ hg => weight hg
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    sum_boole,sum_boole,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm I.card] at h
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ hd) hm).trans
    (h.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (ht M)) _) (ht T)))

lemma total (k t : ℕ) :
    (remainder A k t (reserved A)).card+(doubles A k t).card+(triples A k t).card ≤
    2*(inner A k t).card+(terminals A k t).card := by
  let D := remainder A k t (reserved A)
  let M := doubles A k t
  let T := triples A k t \ terminals A k t
  have hd : Disjoint D M := disjoint_left.mpr fun _ h e => double_out e (mem_sdiff.mp h).1
  have ht : Disjoint (D ∪ M) T := by
    apply disjoint_left.mpr
    intro g h e
    have he := (mem_sdiff.mp e).1
    rcases mem_union.mp h with h|h
    · exact outside (layer_sub (mem_sdiff.mp (mem_filter.mp he).1).1) (mem_sdiff.mp h).1
    exact triple_not_double he h
  have ho (g) (hg : g ∈ D ∪ M ∪ T) : ∃ h ∈ inner A k t, Feeds C g h := by
    rcases mem_union.mp hg with h|h
    · rcases mem_union.mp h with h|h
      · exact wet (inner_forward f (Subset.refl _) _ h)
      exact double_forward f h
    obtain ⟨hu,he⟩ := mem_sdiff.mp h
    have hn : ¬ users C g ⊆ reserved A := fun e => he (mem_filter.mpr ⟨hu,e⟩)
    obtain ⟨r,hr,nr⟩ := not_subset.mp hn
    have er := mem_users.mp hr
    exact wet ⟨r,stays (mem_sdiff.mp (mem_filter.mp hu).1).1 er nr,er⟩
  have h : (D ∪ M ∪ T).card ≤ 2*(inner A k t).card :=
    (occupy _ _ ho).trans ((sum_le_sum fun _ _ => slot_bound _ _).trans_eq (by simp [mul_comm]))
  rw [card_union_of_disjoint ht,card_union_of_disjoint hd] at h
  have hs : T.card+(terminals A k t).card = (triples A k t).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  change D.card+M.card+_ ≤ _
  omega

theorem terminal_cost (k t : ℕ) :
    2*(remainder A k t (directSet A)).card+(remainder A k t (reserved A)).card ≤
    4*(inner A k t).card+(terminals A k t).card := by
  have := weighted f k t
  have := total f k t
  omega

end QGCT.Quantum.Tripod
