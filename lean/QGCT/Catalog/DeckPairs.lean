module

public import QGCT.Catalog.DeckAccess
public import Mathlib.Data.Finset.Powerset

/-!
# A quadratic family of pair selectors

Use every unordered pair of active input positions. Their positive
conjunctions can be set independently in pairs, with no restriction
on any input outside the specified positions.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Deck

variable {I : Type} {A B : Pool m}

variable {n : ℕ}

abbrev Pair (n : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard 2)

theorem pair_count (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem pair_size (a : Pair n) : a.val.card = 2 := (Finset.mem_powersetCard.mp a.property).2

variable (e : Fin n ↪ Fin m) {a z : Pair n}

def bars (a : Pair n) := a.val.map e

def reserveBits (e : Fin n ↪ Fin m) := (Finset.univ.map e)ᶜ

theorem bars_card (a : Pair n) : (bars e a).card = 2 := by
  rw [bars,Finset.card_map,pair_size]

theorem reserve_card : (reserveBits e).card = m-n := by
  simp [reserveBits,Finset.card_compl]

theorem bars_active {i : Fin m} (hi : i ∈ bars e a) : i ∉ reserveBits e := by
  intro hn
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hi
  exact Finset.mem_compl.mp hn (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩)

theorem witness (hne : a ≠ z) : ∃ i ∈ bars e a, i ∉ bars e z := by
  by_contra hn
  have hs : bars e a ⊆ bars e z := by
    intro i hi
    exact by_contra fun ht => hn ⟨i,hi,ht⟩
  have he := Finset.eq_of_subset_of_card_le hs (by rw [bars_card,bars_card])
  exact hne (Subtype.ext (Finset.map_injective e he))

def select (a : Pair n) : BooleanFunction m :=
  fun x => decide (∀ i ∈ bars e a, x i = true)

theorem select_iff (a : Pair n) (x : BitString m) :
    select e a x = true ↔ ∀ i ∈ bars e a, x i = true := decide_eq_true_iff

theorem select_ready (a : Pair n) : Next (inputs m) (select e a) := by
  obtain ⟨u,v,_,he⟩ := Finset.card_eq_two.mp (bars_card e a)
  have hx : select e a = (fun x => x u && x v) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [select_iff,he]
  rw [hx]
  exact Next.and ⟨u,rfl⟩ ⟨v,rfl⟩

theorem select_congr {x y : BitString m} (h : ∀ i ∈ bars e a, x i = y i) :
    select e a x = select e a y := by
  apply Bool.eq_iff_iff.mpr
  rw [select_iff,select_iff]
  exact ⟨fun hx i hi => (h _ hi).symm.trans (hx _ hi),fun hy i hi => (h _ hi).trans (hy _ hi)⟩

theorem check_selector (hne : a ≠ z) {x : BitString m} {b : Bool}
    (hon : b = true → ∀ i ∈ bars e a, x i = true)
    (hoff : b = false → ∀ i ∈ bars e a, i ∉ bars e z → x i = false) :
    select e a x = b := by
  cases b with
  | true => exact (select_iff _ _ _).mpr (hon rfl)
  | false =>
    obtain ⟨i,hi,hu⟩ := witness e hne
    have hn : ¬ select e a x = true := fun ht =>
      Bool.false_ne_true ((hoff rfl _ hi hu).symm.trans ((select_iff _ _ _).mp ht i hi))
    simpa using hn

def axes (a z : Pair n) := bars e a ∪ bars e z

theorem axes_size (a z : Pair n) : (axes e a z).card ≤ 4 :=
  (Finset.card_union_le _ _).trans (by rw [bars_card,bars_card])

theorem realize (hne : a ≠ z) (b c : Bool) (w : BitString m) :
    ∃ x : BitString m, select e a x = b ∧ select e z x = c ∧
      ∀ i ∉ axes e a z, x i = w i := by
  let x : BitString m := fun i => if i ∈ axes e a z then
    decide ((i ∈ bars e a ∧ b = true) ∨ (i ∈ bars e z ∧ c = true)) else w i
  refine ⟨x,check_selector e hne ?_ ?_,check_selector e hne.symm ?_ ?_,
    fun i hi => by simp [x,hi]⟩
  · intro hb i hi
    simp [x,axes,hi,hb]
  · intro hb i hi hn
    simp [x,axes,hi,hn,hb]
  · intro hc i hi
    simp [x,axes,hi,hc]
  intro hc i hi hn
  simp [x,axes,hi,hn,hc]

end Deck

end QGCT.Catalog
