module

public import QGCT.Quantum.BridgeMenu

/-!
# A programmable family of local graphs

Program a finite family of readouts by changing coordinates in L.
The remaining coordinates vary only with their own data entry.
The large dormant matrix Y can be prescribed without using any
program coordinates incident to it.
-/

@[expose] public section

noncomputable section

open Finset Cslib QGCT.BooleanSemantics QGCT.Quantum.Switch

namespace QGCT.Quantum.Bridge

variable {m k : ℕ} {J : Type} {D X Y : Finset (Fin m)} {p q : Fin m}
    {L : Finset (Fin (m*m))} {read : J → BitString (m*m) → Bool}

def positions (D X : Finset (Fin m)) (p : Fin m) := (D.erase p ×ˢ D) \ (X ×ˢ X)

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

def width (k : ℕ) := 2*(k+12)+1

def reserve (k : ℕ) := width k + 3*(width k*width k)

theorem install_in (hX : X.card ≤ k) (hd : Disjoint X Y)
    (hc : Room Y L (reserve k))
    (hr : ∀ D : Finset (Fin m), X ⊆ D → 2*(X.card+12) ≤ D.card →
      ∀ s : J, Menu D X (read s)) :
    ∃ p, Nonempty (Device univ (Y ∪ X) p ∅ L read) := by
  have hm := hc.space
  have hw : width k ≤ reserve k := Nat.le_add_right _ _
  have hW : width k = 2*(k+12)+1 := rfl
  have hs : X ⊆ Yᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp hd hx)
  obtain ⟨D,hD,hD',hcard⟩ := exists_subsuperset_card_eq hs
    (show X.card ≤ 2*(k+12) by omega) (by rw [card_compl,Fintype.card_fin]; omega)
  obtain ⟨p,hp,hpx⟩ := exists_mem_notMem_of_card_lt_card
    (show X.card < D.card by omega)
  obtain ⟨q,hq',hq⟩ := exists_mem_notMem_of_card_lt_card
    (show D.card < (Yᶜ).card by rw [card_compl,Fintype.card_fin]; omega)
  let U := insert q D
  have hU : Disjoint U Y := disjoint_left.mpr (fun _ h => mem_compl.mp (insert_subset hq' hD' h))
  have hcard' : U.card = width k := by unfold U; rw [card_insert_of_notMem hq,hcard];rfl
  obtain ⟨A⟩ := start hD hp hpx hq (hr D hD (by omega)) L
  let R := positions U X p
  have hR : U.card+3*R.card ≤ reserve k := by
    have hb : R.card ≤ U.card*U.card := by
      apply (card_le_card sdiff_subset).trans
      rw [card_product]
      exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
    unfold reserve
    rw [← hcard']
    omega
  have hport (t) (ht : t ∈ R) : t.1 ∈ U ∧ t.2 ∈ U ∧ t.1 ≠ p ∧ ¬ (t.1 ∈ X ∧ t.2 ∈ X) := by
    simp only [R,positions,mem_sdiff,mem_product,mem_erase] at ht
    exact ⟨ht.1.1.2,ht.1.2,ht.1.1.1,ht.2⟩
  obtain ⟨E,hE,hE',⟨B⟩⟩ := A.compile_in hU hport (hc.mono (Subset.refl _) hR)
  change E.card ≤ U.card+3*R.card at hE'
  exact ⟨p,B.expand hE (by omega)⟩

theorem install (hX : X.card ≤ k) (hd : Disjoint X Y) (hl : L ⊆ arcInputs m)
    (hc : 2*(Y.card+reserve k)*m < L.card)
    (hr : ∀ D : Finset (Fin m), X ⊆ D → 2*(X.card+12) ≤ D.card →
      ∀ s : J, Menu D X (read s)) :
    ∃ p, Nonempty (Device univ (Y ∪ X) p ∅ L read) :=
  install_in hX hd (Room.of_count hl hc) hr

end QGCT.Quantum.Bridge
