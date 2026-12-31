module

public import QGCT.Quantum.ScatterEncoding
public import QGCT.Quantum.TokenEmbedding

/-!
# Twenty disjoint blocks of control vertices

Each nonloop arc can be lost to at most two blocks. The complement of
any one block thus supplies a data region independent of its controls.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter

open QGCT.Quantum.Switch QGCT.Quantum.Shield

variable {m : ℕ} {D T : Finset (Fin (m*m))} {u v : Fin m} {i j : Fin 20}

structure Blocks (m : ℕ) where
  slot : (Fin 20 × Fin 20) ↪ Fin m

theorem blocks (hm : 400 ≤ m) : Nonempty (Blocks m) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 20 × Fin 20) ≤ Fintype.card (Fin m) by simpa)
  exact ⟨⟨e⟩⟩

namespace Blocks

variable (B : Blocks m)

def spare (i : Fin 20) := univ.image fun a => B.slot (i,a)

lemma disjoint (hi : v ∈ B.spare i) (hj : v ∈ B.spare j) : i = j := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  obtain ⟨b,_,he⟩ := mem_image.mp hj
  exact congrArg Prod.fst (B.slot.injective he.symm)

lemma spare_card (i : Fin 20) : (B.spare i).card = 20 := by
  rw [spare,card_image_of_injective,card_univ,Fintype.card_fin]
  exact fun _ _ h => congrArg Prod.snd (B.slot.injective h)

lemma in_spare (i a : Fin 20) : B.slot (i,a) ∈ B.spare i :=
  mem_image.mpr ⟨a,mem_univ _,rfl⟩

def data (i : Fin 20) := (arcInputs m) ∩ internal (B.spare i)ᶜ

@[simp] lemma data_iff : edge v u ∈ B.data i ↔
    v ≠ u ∧ v ∉ B.spare i ∧ u ∉ B.spare i := by
  simp [data,internal_iff,arcInputs,edge]

abbrev Point (i : Fin 20) := ↥(B.data i)

def side (i : Fin 20) (D : Finset (Fin (m*m))) :=
  univ.filter (fun j : B.Point i => j.val ∈ D)

@[simp] lemma side_iff {a : B.Point i} : a ∈ B.side i D ↔ a.val ∈ D := by simp [side]

lemma side_compl (i : Fin 20) (D : Finset (Fin (m*m))) :
    B.side i Dᶜ = (B.side i D)ᶜ := by ext; simp

lemma side_card (i : Fin 20) (D : Finset (Fin (m*m))) :
    (B.side i D).card = ((arcInputs m) ∩ D ∩ B.data i).card := by
  have he : (B.side i D).image Subtype.val = (arcInputs m) ∩ D ∩ B.data i := by
    ext a
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp e.property).1,
        (B.side_iff.mp he)⟩,e.property⟩
    intro h
    obtain ⟨ha,hb⟩ := mem_inter.mp h
    exact mem_image.mpr ⟨⟨a,hb⟩,B.side_iff.mpr (mem_inter.mp ha).2,rfl⟩
  rw [← he,card_image_of_injective _ Subtype.val_injective]

def loss (T : Finset (Fin (m*m))) (i : Fin 20) := (T \ B.data i).card

lemma loss_total (ht : T ⊆ arcInputs m) : ∑ i, B.loss T i ≤ 2*T.card := by
  have h (e) (he : e ∈ T) : (univ.filter (fun i => e ∉ B.data i)).card ≤ 2 := by
    obtain ⟨⟨a,b⟩,hne,rfl⟩ := mem_image.mp (ht he)
    let A (v) := univ.filter (fun i => v ∈ B.spare i)
    have le (v) : (A v).card ≤ 1 := card_le_one.mpr
      fun _ hi _ hj => B.disjoint (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have hs : univ.filter (fun i => edge a b ∉ B.data i) ⊆ A a ∪ A b := by
      intro i hi
      by_cases ha : a ∈ B.spare i
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ha⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by
        by_contra hb
        exact (mem_filter.mp hi).2 (B.data_iff.mpr ⟨(mem_activeArcs.mp hne).1,ha,hb⟩)⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add (le a) (le b)))
  calc
    _ = ∑ i, ∑ e ∈ T, if e ∉ B.data i then 1 else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter]
      simp [loss,sdiff_eq_filter]
    _ = ∑ e ∈ T, (univ.filter fun i => e ∉ B.data i).card := by
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter]
      simp
    _ ≤ ∑ _ ∈ T, 2 := sum_le_sum h
    _ = _ := by simp [mul_comm]

end Blocks

end QGCT.Quantum.Scatter
