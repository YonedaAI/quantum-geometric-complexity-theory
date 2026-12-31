module

public import QGCT.Quantum.ResidualInstall

/-!
# A finite address program avoiding the common vertices
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open Equiv.Perm

variable {m k t : ℕ} {J : Type} {D X W B : Finset (Fin m)} {p a b u w v q d : Fin m}
    {R : Finset (Arc m)} {L S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}
    {U : Fin (m*m) → Finset (Fin m)} {z : BitString (m*m)}
    {A : Device D X p R S read}

open scoped Classical

private lemma start (hs : X ⊆ D) (hp : p ∈ D) (hx : p ∉ X) (hq : q ∉ D)
    (hr : ∀ s : J, Menu D X (read s)) (L : Finset (Fin (m*m))) :
    Nonempty (Device (insert q D) X p (positions (insert q D) X p) L read) := by
  choose G hG using hr
  have hqx : q ∉ X := fun h => hq (hs h)
  refine ⟨⟨fun s x => graft D (fill X (G s) x) p q,hs.trans (subset_insert _ _),
    mem_insert_of_mem hp,hx,fun s x => (inserted hp hq).trans (hG s x),?_,?_,?_,?_⟩⟩
  · intro s x i j hi hj
    simp [graft,fill,ne_of_mem_of_not_mem hi hx,ne_of_mem_of_not_mem hi hqx,hi,hj,hs hj]
  · intro s t x y j _
    simp [graft]
  · intro s x y i j _ _ he
    unfold graft fill
    grind
  intro s t x i j hi hj hn _
  simp only [positions,mem_sdiff,mem_product,mem_erase] at hn
  unfold graft fill
  grind

def size (k t : ℕ) := width k + 2*t + (4+2*t)*(width k*width k)

theorem before_program (hX : X.card ≤ k) (hd : Disjoint X B)
    (hB : B.card ≤ t) (ho : Offers L U B (size k t))
    (hsup : ∀ i ∈ L, (U i).card ≤ t) (hspace : size k t ≤ m)
    (z : BitString (m*m)) (hr : ∀ D : Finset (Fin m), X ⊆ D → 2*(X.card+12) ≤ D.card →
      ∀ s : J, Menu D X (read s)) :
    ∃ p, ∃ D W : Finset (Fin m), 1 < D.card ∧ D.card+2*W.card ≤ size k t ∧
      ∃ T ⊆ L, ∃ A : Device D X p ∅ T read, Pending A B W L U z := by
  have hm : width k + 2*t ≤ m := (Nat.le_add_right _ _).trans hspace
  have hW : width k = 2*(k+12)+1 := rfl
  have hs : X ⊆ Bᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp hd hx)
  obtain ⟨D,hD,hD',hcard⟩ := exists_subsuperset_card_eq hs
    (show X.card ≤ 2*(k+12) by omega) (by rw [card_compl,Fintype.card_fin]; omega)
  obtain ⟨p,hp,hpx⟩ := exists_mem_notMem_of_card_lt_card
    (show X.card < D.card by omega)
  obtain ⟨q,hq',hq⟩ := exists_mem_notMem_of_card_lt_card
    (show D.card < (Bᶜ).card by rw [card_compl,Fintype.card_fin]; omega)
  let F := insert q D
  have hU : Disjoint F B := disjoint_left.mpr (fun _ h => mem_compl.mp (insert_subset hq' hD' h))
  have hcard' : F.card = width k := by unfold F; rw [card_insert_of_notMem hq,hcard];rfl
  obtain ⟨A⟩ := start hD hp hpx hq (hr D hD (by omega)) ∅
  let R := positions F X p
  have hR : F.card+2*B.card+(4+2*t)*R.card ≤ size k t := by
    have hb : R.card ≤ F.card*F.card := by
      apply (card_le_card sdiff_subset).trans
      rw [card_product]
      exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
    unfold size
    rw [← hcard']
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hb)
  have hport (q) (ht : q ∈ R) : q.1 ∈ F ∧ q.2 ∈ F ∧ q.1 ≠ p ∧ ¬ (q.1 ∈ X ∧ q.2 ∈ X) := by
    simp only [R,positions,mem_sdiff,mem_product,mem_erase] at ht
    exact ⟨ht.1.1.2,ht.1.2,ht.1.1.1,ht.2⟩
  have prior : Pending A B B L U z :=
    ⟨hU,le_rfl,empty_subset _,by simp [Paired.recorded],by simp⟩
  obtain ⟨E,W,he,hw,ht⟩ := before_install prior ho hsup hspace hport hR
  exact ⟨p,E,W,lt_of_lt_of_le (by omega : 1 < F.card) (card_le_card he),hw,ht⟩

theorem program (hX : X.card ≤ k) (hd : Disjoint X B)
    (hB : B.card ≤ t) (ho : Offers L U B (size k t))
    (hsup : ∀ i ∈ L, (U i).card ≤ t) (hspace : size k t ≤ m)
    (z : BitString (m*m)) (hr : ∀ D : Finset (Fin m), X ⊆ D → 2*(X.card+12) ≤ D.card →
      ∀ s : J, Menu D X (read s)) :
    ∃ p, ∃ T ⊆ L, ∃ A : Device univ X p ∅ T read, Secured A B U z := by
  obtain ⟨p,D,W,_,hw,T,hT,A,hA⟩ := before_program hX hd hB ho hsup hspace z hr
  exact ⟨p,T,hT,secure hA (hw.trans hspace)⟩

end QGCT.Quantum.Residual
