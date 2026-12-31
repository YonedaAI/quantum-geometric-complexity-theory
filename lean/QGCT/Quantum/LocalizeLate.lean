module

public import QGCT.Quantum.BridgeCharge

/-!
# Reserving a bounded set of late controls before choosing data
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components


namespace QGCT.Quantum.Localize

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge

variable {m k : ℕ} {L : Finset (Fin (m*m))}

private lemma color_count {t : ℕ} (a : Fin t ↪ Fin m) (D : Finset (Fin m)) :
    (univ.filter fun i => a i ∈ D).card ≤ D.card :=
  card_le_card_of_injOn a (fun _ h => (mem_filter.mp h).2) a.injective.injOn

theorem reserve_controls (hL : L ⊆ arcInputs m) (hc : (8*k+4)*m < L.card) :
    ∃ X : Finset (Fin m), X.card ≤ 4*k+2 ∧
      ∀ B, Disjoint B X → 2*B.card+k ≤ m → Room B L k := by
  obtain ⟨a,b,_,_,hne,he⟩ := Access.matching (T:=Fin (2*k+1)) (X:=∅) hL
    (by rw [card_empty,Fintype.card_fin,show 2*(0+2*(2*k+1)) = 8*k+4 by omega]; exact hc)
  let X := univ.image a ∪ univ.image b
  have hx : X.card ≤ 4*k+2 := (card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans (by simp;omega))
  refine ⟨X,hx,fun B hd hm => ⟨hm,?_⟩⟩
  intro D hD
  let U := univ.filter fun i => a i ∈ D
  let V := univ.filter fun i => b i ∈ D
  have hs : (U ∪ V).card < (univ : Finset (Fin (2*k+1))).card :=
    (card_union_le _ _).trans_lt ((Nat.add_le_add (color_count a _) (color_count b _)).trans_lt
      (by rw [card_univ,Fintype.card_fin];omega))
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card hs
  have ha : a i ∈ X := mem_union_left _ (mem_image_of_mem _ hi)
  have hb : b i ∈ X := mem_union_right _ (mem_image_of_mem _ hi)
  simp only [U,V,mem_union,mem_filter,mem_univ,true_and,not_or] at hi'
  exact ⟨a i,b i,notMem_union.mpr ⟨hi'.1,disjoint_right.mp hd ha⟩,
    notMem_union.mpr ⟨hi'.2,disjoint_right.mp hd hb⟩,hne i i,he i⟩

lemma touching (X : Finset (Fin m)) :
    ∃ T : Finset (Fin (m*m)), T.card ≤ 2*X.card*m ∧ ∀ i, i ∉ T →
      (finProdFinEquiv.symm i).1 ∉ X ∧ (finProdFinEquiv.symm i).2 ∉ X := by
  let U := X ×ˢ univ ∪ univ ×ˢ X
  refine ⟨U.image finProdFinEquiv,?_,?_⟩
  · refine card_image_le.trans ((card_union_le _ _).trans ?_)
    rw [card_product,card_product,card_univ,Fintype.card_fin,two_mul,add_mul,mul_comm m]
  intro i hi
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp only [Equiv.symm_apply_apply]
  exact ⟨fun h => hi (mem_image_of_mem _ (mem_union_left _ (mem_product.mpr ⟨h,mem_univ _⟩))),
    fun h => hi (mem_image_of_mem _ (mem_union_right _ (mem_product.mpr ⟨mem_univ _,h⟩)))⟩

end QGCT.Quantum.Localize
