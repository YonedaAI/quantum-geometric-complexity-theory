module

public import QGCT.Quantum.GroveCharge

/-!
# Disjoint payments from bounded outward overlap

Only outward collisions count toward the local budget. An elementary
induction gives a compatible fraction independent of the number of
internal gates in a payment.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Grove


open scoped Classical

variable {α β : Type} {S : Finset α} {d : ℕ}

private lemma sparse (S : Finset α) (F : α → α → Prop)
    (ho : ∀ i ∈ S, (S.filter (F i)).card ≤ d) (hs : S.Nonempty) :
    ∃ i ∈ S, (S.filter (fun j => F j i)).card ≤ d := by
  have he : ∑ i ∈ S, (S.filter fun j => F j i).card = ∑ i ∈ S, (S.filter (F i)).card := by
    have e : ∑ i ∈ S, ∑ j ∈ S, (if F j i then 1 else 0) =
        ∑ j ∈ S, ∑ i ∈ S, (if F j i then 1 else 0) := sum_comm
    simpa only [sum_boole,Nat.cast_id] using e
  by_contra! h
  exact (sum_lt_sum_of_nonempty hs h).not_ge (he.le.trans (sum_le_sum ho))

theorem disjoint_family (S : Finset α) (F : α → α → Prop) (payments : α → Finset β)
    (ho : ∀ i ∈ S, (S.filter (F i)).card ≤ d)
    (hh : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Disjoint (payments i) (payments j) → F i j ∨ F j i) :
    ∃ U ⊆ S, S.card ≤ (2*d+1)*U.card ∧ (↑U : Set α).PairwiseDisjoint payments := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    swap
    · exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp hs],by simp⟩
    obtain ⟨i,hi,hc⟩ := sparse S F ho hs
    let B := insert i (S.filter (F i) ∪ S.filter (fun j => F j i))
    have hb : B.card ≤ 2*d+1 := by
      have hu := (card_union_le _ _).trans (Nat.add_le_add (ho i hi) hc)
      exact (card_insert_le _ _).trans (by omega)
    have hne : i ∉ S \ B := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
    have lt : S \ B ⊂ S := ⟨sdiff_subset,fun h => hne (h hi)⟩
    obtain ⟨U,hu,hn,hd⟩ := ih _ lt (fun j hj =>
      (card_le_card (filter_subset_filter _ sdiff_subset)).trans (ho j (lt.1 hj)))
      (fun x hx y hy => hh x (lt.1 hx) y (lt.1 hy))
    refine ⟨insert i U,insert_subset hi (hu.trans lt.1),?_,?_⟩
    · have h₀ : S.card ≤ (S \ B).card+B.card := card_le_card_sdiff_add_card
      rw [card_insert_of_notMem (fun h => hne (hu h)),mul_add,mul_one]
      omega
    rw [coe_insert]
    refine Set.pairwiseDisjoint_insert.mpr ⟨hd,?_⟩
    intro j hj ne
    by_contra he
    obtain ⟨hj,hb⟩ := mem_sdiff.mp (hu hj)
    refine hb (mem_insert_of_mem (mem_union.mpr ?_))
    exact (hh i hi j hj ne he).imp (fun e => mem_filter.mpr ⟨hj,e⟩)
      (fun e => mem_filter.mpr ⟨hj,e⟩)

end QGCT.Quantum.Grove
