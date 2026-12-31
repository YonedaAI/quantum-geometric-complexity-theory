module

public import QGCT.Quantum.SwitchCore

/-!
# Extending a pair of cyclic witnesses

Insert all vertices carrying exceptional coordinates, then give each
unprotected exceptional row its own clean successor. The remaining
vertices fit on an unprotected path without changing any prescribed arc.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Switch.Frame.Aligned

variable {m : ℕ} {F : Frame m} {Q : Perm (Fin m)} {S X : Finset (Fin m)}

private lemma append (h : F.Aligned S Q) {p : Fin m} (hp : p ∈ S)
    (W : Finset (Fin m)) (hd : Disjoint W S) :
    ∃ Q' : Perm (Fin m), F.Aligned (W ∪ S) Q' ∧
      (∀ r ∈ S, r ≠ p → Q' r = Q r) ∧ (Q' p = Q p ∨ Q' p ∈ W) := by
  induction W using Finset.induction_on with
  | empty => rw [empty_union]; exact ⟨Q,h,fun _ _ _ => rfl, Or.inl rfl⟩
  | @insert x W hx ih =>
    obtain ⟨P,hP,he,_⟩ := ih (disjoint_of_subset_left (subset_insert _ _) hd)
    have hxs := disjoint_left.mp hd (mem_insert_self _ _)
    have hnew : x ∉ W ∪ S := notMem_union.mpr ⟨hx, hxs⟩
    rw [insert_union]
    refine ⟨P * swap p x, hP.insert_vertex (mem_union_right _ hp) hnew, ?_, ?_⟩
    · intro r hr hrp
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hrp (show r ≠ x from fun e => hxs (e ▸ hr)),
        he r hr hrp]
    · right
      rw [Perm.mul_apply, swap_apply_left, (mem_cyclesOn.mp hP.first).2 x hnew]
      exact mem_insert_self _ _

private lemma isolate (h : F.Aligned X Q) (hx : 2 * X.card ≤ m)
    (Z : Finset (Fin m)) (hz : Z ⊆ X) :
    ∃ (P : Perm (Fin m)) (T : Finset (Fin m)), F.Aligned T P ∧ X ⊆ T ∧
      T.card ≤ X.card + Z.card ∧ (∀ p ∈ Z, P p ∉ X) ∧
      (∀ p ∈ X, p ∉ Z → P p = Q p) := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨Q, X, h, Subset.rfl, by simp, by simp, fun _ _ _ => rfl⟩
  | @insert z Z hn ih =>
    obtain ⟨P,T,hP,hxt,ht,hout,he⟩ := ih ((subset_insert _ _).trans hz)
    have hz' := card_le_card hz
    rw [card_insert_of_notMem hn] at hz'
    obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card
      (show T.card < (univ : Finset (Fin m)).card by rw [card_univ, Fintype.card_fin]; omega)
    have hux : u ∉ X := fun h => hu (hxt h)
    refine ⟨P * swap z u, insert u T, hP.insert_vertex (hxt (hz (mem_insert_self _ _))) hu,
      hxt.trans (subset_insert _ _), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hn, card_insert_of_notMem hu]
      omega
    · intro p hp
      have hpu : p ≠ u := fun e => hux (e ▸ hz hp)
      rcases mem_insert.mp hp with rfl | hp'
      · rw [Perm.mul_apply, swap_apply_left, (mem_cyclesOn.mp hP.first).2 _ hu]
        exact hux
      · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (show p ≠ z from fun e => hn (e ▸ hp')) hpu]
        exact hout p hp'
    · intro p hp hpn
      have hpz := not_or.mp (mt mem_insert.mpr hpn)
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hpz.1 (show p ≠ u from fun e => hux (e ▸ hp))]
      exact he _ hp hpz.2

theorem complete (h : F.Aligned S Q) (hs : S ⊆ X) (hx : 2 * X.card ≤ m)
    (D : Finset (Fin m)) (hd : D ⊆ S) (hc : F.c ∉ D) :
    ∃ P : Perm (Fin m), P.IsCycleOn Set.univ ∧ (P * F.turn).IsCycleOn Set.univ ∧
      (∀ p ∈ D, P p = Q p) ∧ (∀ p ∈ X, p ∉ D → P p ∉ X) := by
  have hcS : F.c ∈ S := h.inside (by simp)
  obtain ⟨A,hA,h₁,_⟩ := h.append hcS (X \ S) sdiff_disjoint
  rw [sdiff_union_of_subset hs] at hA
  obtain ⟨B,T,hB,hxt,_,h₂,h₃⟩ := hA.isolate hx (X \ D) sdiff_subset
  obtain ⟨P,hP,h₄,h₅⟩ := hB.append (hxt (hs hcS)) Tᶜ disjoint_compl_left
  rw [show Tᶜ ∪ T = univ by ext; simp] at hP
  refine ⟨P, mem_cyclesOn_univ.mp hP.first, mem_cyclesOn_univ.mp hP.second, ?_, ?_⟩
  · intro p hp
    have hne : p ≠ F.c := fun e => hc (e ▸ hp)
    rw [h₄ _ (hxt (hs (hd hp))) hne, h₃ _ (hs (hd hp)) (fun h => (mem_sdiff.mp h).2 hp),
      h₁ _ (hd hp) hne]
  intro p hp hpn
  have hbp := h₂ p (mem_sdiff.mpr ⟨hp,hpn⟩)
  by_cases he : p = F.c
  · subst p
    rcases h₅ with he | he
    · rw [he]; exact hbp
    · exact fun h => mem_compl.mp he (hxt h)
  rw [h₄ _ (hxt hp) he]
  exact hbp

/-- Set one successor by inserting it if it is new. -/
lemma prescribe (h : F.Aligned S Q) {p q : Fin m} (hp : p ∈ S)
    (hq : q ∈ S → Q p = q) :
    ∃ P : Perm (Fin m), F.Aligned (insert q S) P ∧ P p = q ∧
      ∀ r ∈ S, r ≠ p → P r = Q r := by
  by_cases hnew : q ∈ S
  · rw [insert_eq_of_mem hnew]
    exact ⟨Q,h,hq hnew,fun _ _ _ => rfl⟩
  refine ⟨Q * swap p q, h.insert_vertex hp hnew, ?_, ?_⟩
  · rw [Perm.mul_apply, swap_apply_left, (mem_cyclesOn.mp h.first).2 q hnew]
  · intro r hr hrp
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hrp (show r ≠ q from fun e => hnew (e ▸ hr))]

end QGCT.Quantum.Switch.Frame.Aligned
