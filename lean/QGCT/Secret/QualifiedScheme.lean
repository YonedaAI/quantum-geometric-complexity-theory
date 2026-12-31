module

public import QGCT.Secret.QualifiedSymmetry
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sets

/-!
# A scheme for any generating family of qualified sets

With one secret coordinate, the number of other source bits
is exactly the sum of set sizes minus one per generating
set. Each participant receives one bit for each generating
set to which it belongs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Secret

open scoped Classical
open Cslib Finset

variable {α ι : Type*} {n j : ℕ}


namespace Qualified

variable {M : Set α → Prop} {T : ι → Set α}


theorem Generates.missing (h : Generates M T) {S : Set α} (hs : ¬ M S) :
    ∃ e : ι → α, (∀ t, e t ∈ T t) ∧ ∀ t, e t ∉ S := by
  have hh (t) : ∃ i ∈ T t, i ∉ S := by
    by_contra! hn
    exact hs ((h S).mpr ⟨t,hn⟩)
  choose e he using hh
  exact ⟨e,fun t => (he t).1,fun t => (he t).2⟩

variable [Fintype α] {p : Pivots T}

theorem fixed (a : Index p ↪ Fin n) (l : ∀ i, Slots T i ↪ Fin j)
    {e : ι → α} (hm : ∀ t, e t ∈ T t) {S : Set α} (hn : ∀ t, e t ∉ S)
    (x : BitString n) (i : α) (hi : i ∈ S) : share a l i (change a e x) = share a l i x := by
  have hh : (fun t : Slots T i => piece a t.val i t.property (change a e x)) =
      fun t : Slots T i => piece a t.val i t.property x := by
    funext t
    exact piece_fixed a e hm t.val i t.property (fun he => hn t.val (he ▸ hi)) x
  rw [share,share,hh]

def scheme (h : Generates M T) (a : Index p ↪ Fin n) (l : ∀ i, Slots T i ↪ Fin j) :
    Scheme M n j where
  secret x := x (a none)
  reveal := share a l
  balance := ⟨change a p.root,flip a p.root⟩
  hidden S hs := by
    obtain ⟨e,hm,hn⟩ := h.missing hs
    exact ⟨change a e,fun x => ⟨flip a e x,fixed a l hm hn x⟩⟩
  visible S hs x y hx := by
    obtain ⟨t,ht⟩ := (h S).mp hs
    exact Qualified.visible a l ht hx

variable [Fintype ι]

theorem index_card (p : Pivots T) :
    Fintype.card (Index p) = (∑ t, ((T t).toFinset.card - 1)) + 1 := by
  rw [Fintype.card_option,Fintype.card_sigma]
  apply congrArg (·+1)
  apply sum_congr rfl
  intro t _
  have he : (univ.filter fun i => i ∈ T t ∧ i ≠ p.root t) =
      (T t).toFinset.erase (p.root t) := by ext; simp [and_comm]
  rw [Fintype.card_subtype,he,card_erase_of_mem (Set.mem_toFinset.mpr (p.mem t))]

theorem Generates.exists_scheme (h : Generates M T) (he : ¬ M ∅)
    (hn : (∑ t, ((T t).toFinset.card - 1)) + 1 ≤ n)
    (hj : ∀ i, Fintype.card (Slots T i) ≤ j) : Nonempty (Scheme M n j) := by
  obtain ⟨p⟩ := h.pivots he
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Index p) ≤ Fintype.card (Fin n) by rwa [Fintype.card_fin,index_card])
  have hl (i) : Nonempty (Slots T i ↪ Fin j) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hj i)
  exact ⟨scheme h a (fun i => Classical.choice (hl i))⟩

end Qualified

end QGCT.Secret