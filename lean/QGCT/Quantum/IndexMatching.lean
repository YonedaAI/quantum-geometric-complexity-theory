module

public import QGCT.Quantum.UniversalIndex

/-!
# Linear-size threshold for fresh query edges

A maximal set of vertex-disjoint arcs covers every remaining arc at
one of its endpoints. Thus even a sparse prescribed set of available
query positions supplies a matching that avoids all the data vertices.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics

namespace QGCT.Quantum.Access

variable {m : ℕ} {X : Finset (Fin m)} {L : Finset (Fin (m*m))}

theorem fresh_arc (hl : L ⊆ arcInputs m) (ht : 2*X.card*m < L.card) :
    ∃ a b : Fin m, a ∉ X ∧ b ∉ X ∧ a ≠ b ∧ edge a b ∈ L := by
  let B := (X ×ˢ univ ∪ univ ×ˢ X).image finProdFinEquiv
  have hb : B.card ≤ 2*X.card*m := by
    apply card_image_le.trans
    apply (card_union_le _ _).trans
    rw [card_product,card_product,card_univ,Fintype.card_fin]
    rw [two_mul,add_mul,mul_comm m]
  obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card (hb.trans_lt ht)
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp (hl hi)
  exact ⟨a,b,fun h => hn (mem_image_of_mem _ (mem_union_left _
      (mem_product.mpr ⟨h,mem_univ b⟩))),
    fun h => hn (mem_image_of_mem _ (mem_union_right _ (mem_product.mpr ⟨mem_univ a,h⟩))),
    (mem_activeArcs.mp ha).1,hi⟩

theorem matching {T : Type} [Fintype T] (hl : L ⊆ arcInputs m)
    (ht : 2*(X.card + 2*Fintype.card T)*m < L.card) :
    ∃ a b : T ↪ Fin m, (∀ i, a i ∉ X) ∧ (∀ i, b i ∉ X) ∧
      (∀ i j, a i ≠ b j) ∧ ∀ i, edge (a i) (b i) ∈ L := by
  classical
  have hm : 0 < m := by
    have hu : L.card ≤ m*m := (card_le_univ _).trans_eq (Fintype.card_fin _)
    apply Nat.pos_of_ne_zero
    intro h
    have hz : m*m = 0 := by rw [h,mul_zero]
    exact (Nat.not_lt_of_ge (hu.trans_eq hz)) (Nat.zero_le _ |>.trans_lt ht)
  suffices h : ∀ S : Finset T, ∃ a b : T → Fin m,
      Set.InjOn a S ∧ Set.InjOn b S ∧ (∀ i ∈ S, a i ∉ X) ∧ (∀ i ∈ S, b i ∉ X) ∧
      (∀ i ∈ S, ∀ j ∈ S, a i ≠ b j) ∧ ∀ i ∈ S, edge (a i) (b i) ∈ L by
    obtain ⟨a,b,ha,hb,hax,hbx,hab,hL⟩ := h univ
    exact ⟨⟨a,fun _ _ h => ha (mem_univ _) (mem_univ _) h⟩,
      ⟨b,fun _ _ h => hb (mem_univ _) (mem_univ _) h⟩,
      fun i => hax i (mem_univ _),fun i => hbx i (mem_univ _),
      fun i j => hab i (mem_univ _) j (mem_univ _),fun i => hL i (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hm⟩,fun _ => ⟨0,hm⟩,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,b,ha,hb,hax,hbx,hab,hL⟩ := ih
    let U := X ∪ S.image a ∪ S.image b
    have hU : U.card ≤ X.card + 2*Fintype.card T := by
      have ha' : (S.image a).card ≤ Fintype.card T := card_image_le.trans (card_le_univ _)
      have hb' : (S.image b).card ≤ Fintype.card T := card_image_le.trans (card_le_univ _)
      have := card_union_le X (S.image a)
      have := card_union_le (X ∪ S.image a) (S.image b)
      unfold U
      omega
    obtain ⟨p,q,hp,hq,hne,hL'⟩ := fresh_arc hl
      ((Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hU)).trans_lt ht)
    obtain ⟨⟨hpx,hpa⟩,hpb⟩ := And.imp_left notMem_union.mp (notMem_union.mp hp)
    obtain ⟨⟨hqx,hqa⟩,hqb⟩ := And.imp_left notMem_union.mp (notMem_union.mp hq)
    have upd (f : T → Fin m) (x) (hs : Set.InjOn f S) (hn : x ∉ S.image f) :
        Set.InjOn (Function.update f i x) (↑(insert i S) : Set T) := by
      intro u hu₀ v hv₀ he
      rcases mem_insert.mp hu₀ with rfl | hu <;> rcases mem_insert.mp hv₀ with rfl | hv
      · rfl
      · rw [Function.update_self,Function.update_of_ne (ne_of_mem_of_not_mem hv hi)] at he
        exact (hn (mem_image.mpr ⟨_,hv,he.symm⟩)).elim
      · rw [Function.update_self,Function.update_of_ne (ne_of_mem_of_not_mem hu hi)] at he
        exact (hn (mem_image.mpr ⟨_,hu,he⟩)).elim
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hu hi),
          Function.update_of_ne (ne_of_mem_of_not_mem hv hi)] at he
        exact hs hu hv he
    refine ⟨Function.update a i p, Function.update b i q, upd a p ha hpa, upd b q hb hqb,
      ?_,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact hax j hj
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact hbx j hj
    · intro j hj₀ k hk₀
      rcases mem_insert.mp hj₀ with rfl | hj <;> rcases mem_insert.mp hk₀ with rfl | hk
      · rwa [Function.update_self,Function.update_self]
      · rw [Function.update_self,Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
        exact fun h => hpb (mem_image.mpr ⟨k,hk,h.symm⟩)
      · rw [Function.update_self,Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact fun h => hqa (mem_image.mpr ⟨j,hj,h⟩)
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi),
          Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
        exact hab _ hj _ hk
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rwa [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi),
        Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      exact hL _ hj

end QGCT.Quantum.Access
