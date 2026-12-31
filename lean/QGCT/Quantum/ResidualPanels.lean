module

public import QGCT.Quantum.ResidualReading
public import QGCT.Quantum.ShieldPanels

/-!
# Promised versions of the three-coordinate tests
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Shield

variable {m k w : ℕ} {E : Finset (Fin (m*m))} {f : BooleanFunction (m*m)}
  {π : BitString (m*m) → Prop}

/-- Each triple can be exercised with any further bounded assignment. -/
structure Panel (π : BitString (m*m) → Prop) (f : BooleanFunction (m*m)) (E : Finset (Fin (m*m))) (k : ℕ) : Prop where
  sub : E ⊆ arcInputs m
  rows : ∀ i ∈ E, ∀ j ∈ E, ∀ l ∈ E, i ≠ j → Apart i j l →
    ∀ R : Finset (Fin (m*m)), i ∉ R → j ∉ R → l ∉ R → R.card ≤ 3*k →
      ∀ z, Table π f i j l R z

lemma Panel.resilient (h : Panel π f E k) (hE : k+8*m+1 < E.card) :
    Robust π f E k := by
  intro i hi R hir hr z
  obtain ⟨j,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert i R).card < E.card by have := card_insert_le i R; omega)
  obtain ⟨hne,hjr⟩ := not_or.mp (mt mem_insert.mpr hj')
  obtain ⟨l,hl,hl'⟩ := exists_mem_notMem_of_card_lt_card
    (show (R ∪ near {i,j}).card < E.card by
      have := card_union_le R (near {i,j})
      have := near_pair i j
      omega)
  obtain ⟨hlr,ho⟩ := notMem_union.mp hl'
  obtain ⟨u,hu,hπ,ht⟩ := h.rows i hi j hj l hl (Ne.symm hne) ho R hir hjr hlr (by omega) z
  refine ⟨table i j l u false false true,table i j l u true false true,hπ _ _ _,hπ _ _ _,?_,?_,?_⟩
  · intro p hp
    simp [table,ne_of_mem_of_not_mem hp hir,ne_of_mem_of_not_mem hp hjr,
      ne_of_mem_of_not_mem hp hlr,hu p hp]
  · intro p hp
    simp [table,hp]
  rw [ht,ht]
  decide

lemma Panel.readout {β : Type*} [LinearOrder β] {L : Finset (Fin (m*m))}
    {r : Fin (m*m) → β} {A : Fin (m*m) → Finset (Fin (m*m))}
    {z : BitString (m*m)} {v : β → BitString (m*m) → Bool}
    (hp : Panel π f E k) (h : Reading π f L r A z v) (hL : L ⊆ E)
    (hc : ∀ i ∈ L, (A i).card ≤ k) (hw : ∀ i ∈ L, (ties L r i).card ≤ w) :
    L.card ≤ (L.image r).card + (8*(k+4*m)+w) := by
  let F (i) := A i ∪ near {i}
  have hd (i) (hi : i ∈ L) : (F i).card ≤ k+4*m :=
    (card_union_le _ _).trans (Nat.add_le_add (hc i hi) ((near_card _).trans_eq (by simp)))
  apply collision_bound L r F hd hw
  intro l hl i hi j hj he
  obtain ⟨hi',hi₀⟩ := mem_sdiff.mp hi
  obtain ⟨hj',hj₀⟩ := mem_sdiff.mp hj
  obtain ⟨hi,hlt⟩ := mem_filter.mp hi'
  obtain ⟨hj,_⟩ := mem_filter.mp hj'
  have hi₁ : i ∉ A l := fun h' => hi₀ (mem_filter.mpr ⟨hi,Or.inl (mem_union_left _ h')⟩)
  have hi₂ : l ∉ F i := fun h' => hi₀ (mem_filter.mpr ⟨hi,Or.inr h'⟩)
  have hj₁ : j ∉ A l := fun h' => hj₀ (mem_filter.mpr ⟨hj,Or.inl (mem_union_left _ h')⟩)
  have hj₂ : l ∉ F j := fun h' => hj₀ (mem_filter.mpr ⟨hj,Or.inr h'⟩)
  obtain ⟨hli,hli'⟩ := notMem_union.mp hi₂
  obtain ⟨hlj,hlj'⟩ := notMem_union.mp hj₂
  have ho : Apart i j l := by
    unfold Apart
    rw [← singleton_union,near_union]
    exact notMem_union.mpr ⟨hli',hlj'⟩
  have hs : (pins A i j l).card ≤ 3*k := by
    have := card_union_le (A i) (A j)
    have := card_union_le (A i ∪ A j) (A l)
    exact (card_le_card sdiff_subset).trans (by have := hc i hi; have := hc j hj; have := hc l hl; omega)
  by_contra hij
  exact h.no_test hi hj hl hij he hlt hi₁ hli hj₁ hlj
    (hp.rows i (hL hi) j (hL hj) l (hL hl) hij ho _ (by simp [pins]) (by simp [pins])
      (by simp [pins]) hs z)

theorem Panel.total (h : Panels f E k) : Panel (fun _ => True) f E k := by
  refine ⟨h.sub,?_⟩
  intro i hi j hj l hl he ho R hir hjr hlr hr z
  obtain ⟨u,hu,ht⟩ := h.rows _ hi _ hj _ hl he ho _ hir hjr hlr hr z
  exact ⟨u,hu,fun _ _ _ => trivial,ht⟩

end QGCT.Quantum.Residual
