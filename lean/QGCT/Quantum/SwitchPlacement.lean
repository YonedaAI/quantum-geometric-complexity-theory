module

public import QGCT.Quantum.SwitchExtension

/-!
# Placing the controlled arcs

The first two arcs may have a common tail, a common head, or opposite
directions. The third has fresh endpoints. Use unused cutting positions
when two prescribed tails or heads coincide.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Switch

variable {m : ℕ} {X : Finset (Fin m)} {u v g d b e : Fin m}

structure Placed (F : Frame m) (X : Finset (Fin m)) (u v g d b e : Fin m) : Prop where
  first : F.g = g
  test : F.b = b
  location : u = F.g ∨ u = F.r ∨ u = F.a
  same : u = F.r ↔ v = d
  xhead : v ∈ F.cuts → F.start u = v
  zhead : d ∈ F.cuts → F.start F.r = d
  yhead : e ∉ F.cuts
  clean : ∀ p ∈ F.cuts, p ∈ X → p = u ∨ p = F.g

private lemma three_fresh (K : Finset (Fin m)) (hk : K.card + 3 ≤ m) :
    ∃ p q s : Fin m, p ∉ K ∧ q ∉ K ∧ s ∉ K ∧ p ≠ q ∧ p ≠ s ∧ q ≠ s := by
  obtain ⟨p,_,hp⟩ := exists_mem_notMem_of_card_lt_card
    (show K.card < (univ : Finset (Fin m)).card by simp; omega)
  obtain ⟨q,_,hq⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert p K).card < (univ : Finset (Fin m)).card by
      rw [card_insert_of_notMem hp, card_univ, Fintype.card_fin]; omega)
  obtain ⟨s,_,hs⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert q (insert p K)).card < (univ : Finset (Fin m)).card by
      rw [card_insert_of_notMem hq, card_insert_of_notMem hp, card_univ, Fintype.card_fin]; omega)
  simp only [mem_insert, not_or] at hq hs
  exact ⟨p,q,s,hp,hq.2,hs.2.2,(Ne.symm hq.1),(Ne.symm hs.2.1),(Ne.symm hs.1)⟩

theorem place (hu : u ∈ X) (hv : v ∈ X) (hg : g ∈ X) (hd : d ∈ X)
    (huv : u ≠ v) (hgd : g ≠ d) (hxz : (u,v) ≠ (g,d))
    (hb : b ∉ X) (he : e ∉ X) (hbe : b ≠ e) (hm : X.card + 5 ≤ m) :
    ∃ F, Placed F X u v g d b e := by
  obtain ⟨p,q,s,hp,hq,hs,hpq,hps,hqs⟩ := three_fresh (insert b (insert e X))
    (by have := card_insert_le b (insert e X); have := card_insert_le e X; omega)
  simp only [mem_insert, not_or] at hp hq hs
  have apart {x y : Fin m} (hx : x ∈ X) (hy : y ∉ X) : x ≠ y := fun h => hy (h ▸ hx)
  by_cases hug : u = g
  · subst g
    have hvd : v ≠ d := fun h => hxz (by rw [h])
    let F : Frame m := ⟨u,p,q,b,s,apart hu hp.2.2,apart hu hq.2.2,apart hu hb,apart hu hs.2.2,
      hpq,hp.1,hps,hq.1,hqs,(Ne.symm hs.1)⟩
    refine ⟨F,rfl,rfl,Or.inl rfl,iff_of_false F.gr hvd,?_,?_,?_,?_⟩
    · simp [F, huv.symm, apart hv hp.2.2, apart hv hq.2.2, apart hv hb, apart hv hs.2.2]
    · simp [F, hgd.symm, apart hd hp.2.2, apart hd hq.2.2, apart hd hb, apart hd hs.2.2]
    · simp [F, (apart hu he).symm, (Ne.symm hp.2.1), (Ne.symm hq.2.1), hbe.symm, (Ne.symm hs.2.1)]
    · intro t ht htx
      rcases F.mem_cuts.mp ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (hp.2.2 htx).elim
      · exact (hq.2.2 htx).elim
      · exact (hb htx).elim
      · exact (hs.2.2 htx).elim
  by_cases hvd : v = d
  · subst d
    let F : Frame m := ⟨g,u,q,b,s,(Ne.symm hug),apart hg hq.2.2,apart hg hb,apart hg hs.2.2,
      apart hu hq.2.2,apart hu hb,apart hu hs.2.2,hq.1,hqs,(Ne.symm hs.1)⟩
    have hvc : v ∉ F.cuts := by
      simp [F, hgd.symm, huv.symm, apart hv hq.2.2, apart hv hb, apart hv hs.2.2]
    refine ⟨F,rfl,rfl,Or.inr (Or.inl rfl),iff_of_true rfl rfl,
      fun h => (hvc h).elim,fun h => (hvc h).elim,?_,?_⟩
    · simp [F, (apart hu he).symm, (apart hg he).symm, (Ne.symm hq.2.1), hbe.symm, (Ne.symm hs.2.1)]
    · intro t ht htx
      rcases F.mem_cuts.mp ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact (hq.2.2 htx).elim
      · exact (hb htx).elim
      · exact (hs.2.2 htx).elim
  let F : Frame m := ⟨g,p,u,b,s,apart hg hp.2.2,(Ne.symm hug),apart hg hb,apart hg hs.2.2,
    (apart hu hp.2.2).symm,hp.1,hps,apart hu hb,apart hu hs.2.2,(Ne.symm hs.1)⟩
  refine ⟨F,rfl,rfl,Or.inr (Or.inr rfl),iff_of_false F.ra.symm hvd,?_,?_,?_,?_⟩
  · intro h
    have heq : v = g := by
      simpa [F, huv.symm, apart hv hp.2.2, apart hv hb, apart hv hs.2.2] using h
    exact F.start_a.trans heq.symm
  · intro h
    have heq : d = u := by
      simpa [F, hgd.symm, apart hd hp.2.2, apart hd hb, apart hd hs.2.2] using h
    exact F.start_r.trans heq.symm
  · simp [F, (apart hg he).symm, (apart hu he).symm, (Ne.symm hp.2.1), hbe.symm, (Ne.symm hs.2.1)]
  · intro t ht htx
    rcases F.mem_cuts.mp ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr rfl
    · exact (hp.2.2 htx).elim
    · exact Or.inl rfl
    · exact (hb htx).elim
    · exact (hs.2.2 htx).elim

namespace Placed

variable {F : Frame m} (h : Placed F X u v g d b e)
include h

theorem realize_full (hv : v ∈ X) (hd : d ∈ X) (he : e ∉ X) (hm : 2 * (X.card + 6) ≤ m) :
    ∃ Q : Perm (Fin m), Q.IsCycleOn Set.univ ∧ (Q * F.turn).IsCycleOn Set.univ ∧
      Q u = v ∧ Q F.r = d ∧ Q F.b = e ∧
      ∀ p ∈ insert e (X ∪ F.cuts), p ∉ ({u,F.r,F.b} : Finset (Fin m)) → Q p ∉ insert e (X ∪ F.cuts) := by
  have hu : u ∈ F.cuts := by
    rcases h.location with h' | h' | h' <;> simp [h']
  have ub : u ≠ F.b := by
    rcases h.location with h' | h' | h'
    · exact h' ▸ F.gb
    · exact h' ▸ F.rb
    · exact h' ▸ F.ab
  have cu : F.c ≠ u := by
    rcases h.location with h' | h' | h'
    · exact h' ▸ F.gc.symm
    · exact h' ▸ F.rc.symm
    · exact h' ▸ F.ac.symm
  obtain ⟨P,hP,hx,hx'⟩ := F.aligned_start.prescribe hu h.xhead
  have hpd (hd' : d ∈ insert v F.cuts) : P F.r = d := by
    by_cases hur : u = F.r
    · rw [← hur, hx, h.same.mp hur]
    have hdv : d ≠ v := fun h' => hur (h.same.mpr h'.symm)
    exact (hx' _ (by simp) (Ne.symm hur)).trans (h.zhead ((mem_insert.mp hd').resolve_left hdv))
  obtain ⟨L,hL,hz,hz'⟩ := hP.prescribe (p := F.r) (by simp) hpd
  have hlu : L u = v := by
    by_cases hur : u = F.r
    · rw [hur, hz, h.same.mp hur]
    · exact (hz' _ (mem_insert_of_mem hu) hur).trans hx
  have hne : e ∉ insert d (insert v F.cuts) := by
    simp [h.yhead, show e ≠ d from fun heq => he (heq.symm ▸ hd),
      show e ≠ v from fun heq => he (heq.symm ▸ hv)]
  obtain ⟨M,hM,hy,hy'⟩ := hL.prescribe (p := F.b) (q := e) (by simp) (fun h' => (hne h').elim)
  let Y := insert e (X ∪ F.cuts)
  have hsub : insert e (insert d (insert v F.cuts)) ⊆ Y := by
    exact insert_subset_insert e (insert_subset (mem_union_left _ hd)
      (insert_subset (mem_union_left _ hv) subset_union_right))
  have hcard : 2 * Y.card ≤ m := by
    have hc : F.cuts.card ≤ 5 := by
      unfold Frame.cuts
      exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (by simp)))))))
    have := card_union_le X F.cuts
    have := card_insert_le e (X ∪ F.cuts)
    unfold Y
    omega
  have hsub' : ({u,F.r,F.b} : Finset (Fin m)) ⊆ insert e (insert d (insert v F.cuts)) := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp [hu]
  obtain ⟨Q,hQ,hQ',heq,hout⟩ := hM.complete hsub hcard _ hsub' (by simp [cu, F.rc.symm, F.bc.symm])
  refine ⟨Q,hQ,hQ',?_,?_,?_,hout⟩
  · rw [heq u (by simp), hy' _ (by simp [hu]) ub, hlu]
  · rw [heq F.r (by simp), hy' _ (by simp) F.rb, hz]
  · rw [heq F.b (by simp), hy]

theorem realize (hv : v ∈ X) (hd : d ∈ X) (he : e ∉ X) (hm : 2 * (X.card + 6) ≤ m) :
    ∃ Q : Perm (Fin m), Q.IsCycleOn Set.univ ∧ (Q * F.turn).IsCycleOn Set.univ ∧
      Q u = v ∧ Q F.r = d ∧ Q F.b = e ∧
      ∀ p ∈ X ∪ F.cuts, p ∉ ({u,F.r,F.b} : Finset (Fin m)) → Q p ∉ X := by
  obtain ⟨Q,hQ,hP,hx,hy,hz,hout⟩ := h.realize_full hv hd he hm
  exact ⟨Q,hQ,hP,hx,hy,hz,fun p hp hn hx => hout p (mem_insert_of_mem hp) hn
    (mem_insert_of_mem (mem_union_left _ hx))⟩

end Placed
end QGCT.Quantum.Switch
