module

public import QGCT.Quantum.CrestConflict

/-!
# Forward payment outside a restricted tree
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {d e : ℕ} {U V : Finset (Fin C.size)}
    {t : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Quad

variable (a : D.Quad k P X Y T b U V F)

include a

omit a in
def extra (D : Frame C A π) (P : ℕ) (Y : Finset (Fin C.size))
    (T : Finset (Fin n)) (b : Bool) (V F : Finset (Fin C.size)) :=
  D.paid (8*P) Y T b \ ((D.marks T ∪ F) ∪ V)

lemma pressure :
    (extra D P Y T b V F).card + F.card ≤ 4 + (F ∩ D.marks T).card := by
  have h₁ : D.marks T ∪ F ∪ V ⊆ D.paid (8*P) Y T b :=
    union_subset (union_subset (a.grade.marks_paid a.targets b)
      (fun _ h => a.boundary h)) (fun _ h => a.enter h)
  have h₂ : Disjoint (D.marks T ∪ F) V := disjoint_right.mpr fun _ h he =>
    a.below_clear h ((union_subset (marked_front a.targets) a.direct) he)
  have h₃ := card_sdiff_add_card_eq_card h₁
  rw [card_union_of_disjoint h₂,a.sites] at h₃
  have h₄ := card_union_add_card_inter F (D.marks T)
  rw [union_comm,a.leaf_count] at h₄
  have := a.small
  unfold extra
  omega

lemma away (hg : g ∈ D.rest k X Y \ V) (he : g ∈ D.paid (8*P) Y T b) :
    g ∈ extra D P Y T b V F := by
  refine mem_sdiff.mpr ⟨he,notMem_union.mpr ⟨?_,(mem_sdiff.mp hg).2⟩⟩
  exact fun h => (mem_sdiff.mp (mem_sdiff.mp hg).1).2
    (union_subset (marked_front a.targets) a.direct h)

lemma exit_rest (hg : g ∈ D.rest k X Y \ V) (hv : h ∈ D.exits g) (hr : h ∈ D.rest k X Y) :
    h ∈ D.rest k X Y \ V := by
  refine mem_sdiff.mpr ⟨hr,fun he => ?_⟩
  rcases mem_union.mp (a.prior _ he _ hv) with hu|hu
  · exact (mem_sdiff.mp (mem_sdiff.mp hg).1).2 (a.upper hu)
  exact (mem_sdiff.mp hg).2 hu

lemma sink_fixed (hg : g ∈ F) (hn : g ∈ D.marks T ∨ ∃ i p, D.Pair g b (.input i) p) :
    D.FixedAt (8*P) T b 1 (.gate g) b := by
  obtain ⟨i,hi,c,v,hv,hp⟩ := a.gate_rule hg
  apply FixedAt.reduce (d:=8) _ le_rfl
  rcases hn with hn|⟨_,_,h⟩
  · obtain ⟨j,hj,hr⟩ := mem_biUnion.mp hn
    have hh := independent.single a.toRegular.independent (a.targets hj) hi hr hp.left
    exact hp.constant a.toRules (D.raw P b (hh ▸ hj)) (a.fixed _ hv)
  rw [hp.bit h] at hp
  exact hp.swap.force a.toRules (a.fixed _ hv)

lemma first_site (hg : g ∈ F) (hf : D.FixedAt (8*P) T b 1 (.gate g) b)
    (hu : u ∈ D.exits g) : u ∈ extra D P Y T b V F :=
  a.away (a.gate_out hg hu) (a.grade.earn ((safe_front (a.direct hg)).step hu).clear hu hf (by decide))

lemma second_site (hg : g ∈ F) (hh : h ∈ F) (ne : g ≠ h)
    (hf : D.FixedAt (8*P) T b 1 (.gate g) b) (hp : D.FixedAt (8*P) T b 1 (.gate h) b)
    (hu : u ∈ D.exits g) (he : u ∈ D.exits h) :
    D.FixedAt (8*P) T b 3 (.gate u) b ∧
    ∃ v ∈ extra D P Y T b V F, v ∈ D.exits u ∧ v ∈ D.rest k X Y \ V := by
  have hq := (safe_front (a.direct hg)).step hu
  obtain ⟨_,hv⟩ := a.two hq.clear.mass hu he (fun e => ne (Wire.gate.inj e.symm))
  have hfx := hv.constant a.grade hf hp
  have hr := a.gate_out hg hu
  obtain ⟨v,hv,hd⟩ := a.merged (mem_sdiff.mp hr).1 (a.direct hg) (a.direct hh) ne (feeds hu) (feeds he)
  have hv' : v ∈ D.exits u := mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hd⟩
  have h₁ := a.exit_rest hr hv' hv
  exact ⟨hfx,v,a.away h₁ (a.grade.earn (hq.step hv').clear hv' hfx (by decide)),hv',h₁⟩

lemma two_sites (hg : g ∈ F) (hh : h ∈ F) (ne : g ≠ h)
    (hf : D.FixedAt (8*P) T b 1 (.gate g) b) (hp : D.FixedAt (8*P) T b 1 (.gate h) b) :
    2 ≤ (extra D P Y T b V F).card := by
  obtain ⟨u,hu⟩ := a.exit (safe_front (a.direct hg)).clear
  obtain ⟨v,hv⟩ := a.exit (safe_front (a.direct hh)).clear
  apply one_lt_card.mpr
  refine ⟨u,a.first_site hg hf hu,?_⟩
  by_cases e : u = v
  · subst v
    obtain ⟨_,w,hw,he,_⟩ := a.second_site hg hh ne hf hp hu hv
    exact ⟨w,hw,(exit_lt he).ne⟩
  exact ⟨v,a.first_site hh hp hv,e⟩

lemma cap : F.card ≤ 4 := by
  have h := a.pressure
  have h₁ := a.back
  by_cases h₂ : 1 < (F ∩ D.marks T).card
  · obtain ⟨g,hg,t,ht,ne⟩ := one_lt_card.mp h₂
    obtain ⟨hg,hs⟩ := mem_inter.mp hg
    obtain ⟨ht,he⟩ := mem_inter.mp ht
    have := a.two_sites hg ht ne (a.sink_fixed hg (.inl hs)) (a.sink_fixed ht (.inl he))
    omega
  by_cases h₃ : 0 < (F ∩ D.marks T).card
  · obtain ⟨g,hg⟩ := card_pos.mp h₃
    obtain ⟨hg,hs⟩ := mem_inter.mp hg
    obtain ⟨u,hu⟩ := a.exit (safe_front (a.direct hg)).clear
    have := card_pos.mpr (show (extra D P Y T b V F).Nonempty from
      ⟨u,a.first_site hg (a.sink_fixed hg (.inl hs)) hu⟩)
    omega
  omega

end Quad

end QGCT.Quantum.Residual.Frame
