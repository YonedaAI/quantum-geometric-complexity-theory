module

public import QGCT.Quantum.BridgeRoom

/-!
# Assigning every switch to a prescribed address set

Only three clean vertices are needed for each mode-dependent edge.
All choices avoid the as yet unused data vertices.
-/

@[expose] public section

noncomputable section

open Finset Cslib QGCT.BooleanSemantics QGCT.Quantum.Switch

namespace QGCT.Quantum.Bridge.Device

variable {m : ℕ} {J : Type} {D X Y : Finset (Fin m)} {p : Fin m}
    {R : Finset (Arc m)} {L : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}

theorem compile_in (A : Device D X p R L read) (hd : Disjoint D Y)
    (hr : ∀ t ∈ R, t.1 ∈ D ∧ t.2 ∈ D ∧ t.1 ≠ p ∧ ¬ (t.1 ∈ X ∧ t.2 ∈ X))
    (hc : Room Y L (D.card+3*R.card)) :
    ∃ E : Finset (Fin m), Disjoint E Y ∧ E.card ≤ D.card+3*R.card ∧
      Nonempty (Device E X p ∅ L read) := by
  induction R using Finset.induction_on generalizing D with
  | empty => exact ⟨D,hd,by simp,⟨A⟩⟩
  | @insert t R ht ih =>
    obtain ⟨a,b⟩ := t
    obtain ⟨ha,hb,hap,hab⟩ := hr (a,b) (mem_insert_self _ _)
    rw [card_insert_of_notMem ht] at hc ⊢
    have hm := hc.space
    have hh := card_union_le D Y
    obtain ⟨u,w,hu,hw,huw,he⟩ := hc.fresh D (by omega)
    obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert u (insert w (D ∪ Y))).card < (univ : Finset (Fin m)).card by
        have := card_insert_le u (insert w (D ∪ Y))
        have := card_insert_le w (D ∪ Y)
        rw [card_univ,Fintype.card_fin]
        omega)
    simp only [mem_insert,mem_union,not_or] at hu hw hv
    let E := zone D u w v
    have htr : Ports D p a b u w v :=
      ⟨⟨hu.1,hw.1,hv.2.2.1,huw,Ne.symm hv.1,Ne.symm hv.2.1⟩,A.backup,ha,hb,hap⟩
    let B : Device E X p R L read := A.relocate htr he hab
    have hE : Disjoint E Y := by simp [E,zone,hu.2,hw.2,hv.2.2.2,hd]
    have hcard : E.card ≤ D.card+3 := by
      have := card_insert_le u D
      have := card_insert_le w (insert u D)
      have := card_insert_le v (insert w (insert u D))
      unfold E zone
      omega
    have hs : D ⊆ E :=
      (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))
    have hR (t : Arc m) (ht : t ∈ R) :
        t.1 ∈ E ∧ t.2 ∈ E ∧ t.1 ≠ p ∧ ¬(t.1 ∈ X ∧ t.2 ∈ X) := by
      obtain ⟨hx,hy,hj,hn⟩ := hr t (mem_insert_of_mem ht)
      exact ⟨hs hx,hs hy,hj,hn⟩
    obtain ⟨U,hU,hU',hB⟩ := ih B hE hR (hc.mono (Subset.refl _) (by omega))
    exact ⟨U,hU,by omega,hB⟩

theorem compile (A : Device D X p R L read) (hd : Disjoint D Y)
    (hr : ∀ t ∈ R, t.1 ∈ D ∧ t.2 ∈ D ∧ t.1 ≠ p ∧ ¬ (t.1 ∈ X ∧ t.2 ∈ X))
    (hl : L ⊆ arcInputs m) (hc : 2*(D.card+Y.card+3*R.card)*m < L.card) :
    ∃ E : Finset (Fin m), Disjoint E Y ∧ E.card ≤ D.card+3*R.card ∧
      Nonempty (Device E X p ∅ L read) :=
  A.compile_in hd hr (Room.of_count hl (by simpa [add_comm,add_assoc,add_left_comm] using hc))

end QGCT.Quantum.Bridge.Device
