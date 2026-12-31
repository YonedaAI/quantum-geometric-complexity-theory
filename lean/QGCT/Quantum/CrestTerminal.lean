module

public import QGCT.Quantum.CrestFollowers

/-!
# Terminal fanout, polarity, and the private middle gate
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {f : Form (Wire n C.size)}
    {U : Finset (Fin C.size)} {r t : Fin C.size}

open scoped Classical

namespace Mixed

variable (a : D.Mixed k P X Y T b U q u v)

include a

lemma marked_count (he : D.exits v ⊆ D.marks T) : (D.exits v).card ≤ 2 := by
  have h : D.Driven k (8*P) X Y T b v :=
    ⟨a.broad,a.labels,he,fun _ e => a.forced e (.inl (he e))⟩
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < T.card by rw [a.count];decide)
  let _ : Nonempty (Fin n) := ⟨i⟩
  choose! f hf hr using (fun g hg => mem_biUnion.mp (he (show g ∈ D.exits v from hg)))
  have hc : (D.exits v).card ≤ T.card := by
    apply card_le_card_of_injOn f hf
    intro g hg t ht eq
    obtain ⟨r,hr',w,hp⟩ := a.represented _ (hf _ hg)
    have h₁ := ne_of_mem_of_not_mem hr' (disjoint_left.mp a.top_clear hg)
    have h₂ := ne_of_mem_of_not_mem hr' (disjoint_left.mp a.top_clear ht)
    have h₃ : D.Twins (f g) r g := ⟨hp.left,hr _ hg,h₁⟩
    have h₄ : t ∈ D.readers (.input (f g)) := eq ▸ hr _ ht
    rw [a.twins (mem_sdiff.mp (a.labels (hf _ hg))).1 h₃] at h₄
    exact (mem_singleton.mp ((mem_insert.mp h₄).resolve_left h₂.symm)).symm
  exact (h.count (hc.trans a.count.le)).trans ((card_le_card a.downstream).trans a.cap)

lemma upper : (D.exits v).card ≤ 2 := by
  by_cases h : D.exits v ⊆ D.marks T
  · exact a.marked_count h
  obtain ⟨r,hr,hn⟩ := not_subset.mp h
  have he : ((D.exits v).erase r).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro g hg t ht
    obtain ⟨hg,hg'⟩ := mem_erase.mp hg
    obtain ⟨ht,ht'⟩ := mem_erase.mp ht
    by_contra ne
    exact (a.every_pair (a.terminal_payment hr hn) (a.bottom hr) hg' ht' ne).elim
      hg.symm ht.symm
  rw [card_erase_of_mem hr] at he
  omega

lemma clean_terminal (hg : g ∈ D.exits v) (hp : D.Pair g b (.input i) w) : False := by
  have hr := a.terminal_payment hg (a.fresh hg hp)
  have hf := a.forced hg (.inr ⟨_,_,hp⟩)
  obtain ⟨h,hh,ne⟩ : ∃ h ∈ D.exits v, g ≠ h := by
    by_contra! h
    have hs : D.exits v ⊆ {g} := fun _ e => mem_singleton.mpr (h _ e).symm
    have := a.lower.trans (card_le_card hs)
    simp at this
  by_cases he : h ∈ D.marks T
  · exact a.full_pair hr (a.bottom hg) hg hh ne hf (a.forced hh (.inl he))
  exact a.two_direct hr (a.bottom hg) (a.terminal_payment hh he) (a.bottom hh) ne hg hf

lemma single : D.exits u = {v} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr a.after)
  intro r hr
  by_contra hn
  have hd : r ∈ D.frontline k X Y := by
    by_contra he
    have h := a.closed _ hr (mem_sdiff.mpr ⟨live_exit hr,he⟩)
    have hh := exit_lt hr
    have := a.hqu
    simp only [mem_insert,mem_singleton] at h hn
    rcases h with rfl|rfl|rfl <;> omega
  have hp := a.broad.earn (safe_front hd).clear hr
    ((a.fixed _ (by simp : u ∈ ({q,u,v} : Finset _))).reduce (by decide)) (by decide)
  have hs : r ∈ D.payments P Y T b q u v :=
    mem_sdiff.mpr ⟨hp,notMem_union.mpr ⟨a.clean _ hr (notMem_singleton.mp hn),
      fun e => (mem_sdiff.mp (a.middle e)).2 hd⟩⟩
  obtain ⟨g,hg,h,hh,ne⟩ := one_lt_card.mp a.lower
  have hv : r ∈ D.exits v := (a.every_pair hs hd hg hh ne).elim
    (fun e => e.symm ▸ hg) (fun e => e.symm ▸ hh)
  obtain ⟨i,_,t,ht⟩ := front hd
  obtain ⟨_,hpair⟩ := a.toRules.two (safe_front hd).clear.mass ht.first hr (by simp)
  have h := feeds hv
  rw [hpair.deps] at h
  simp [a.huv.ne'] at h

end Mixed

end QGCT.Quantum.Residual.Frame
