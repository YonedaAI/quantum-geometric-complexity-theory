module

public import QGCT.Quantum.CrestPerimeter

/-!
# Restrictions and available exits of a monochromatic branch
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {p w : Wire n C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {d : ℕ} {U V : Finset (Fin C.size)} {t l : Fin C.size}

open scoped Classical

lemma Root.color (a : D.Root k P X Y U q b) :
    ∃ p w, D.Pair q (!b) p w := by
  obtain ⟨_,_,_,_,_,_,_,_,J⟩ := a
  exact ⟨_,_,J.site⟩

lemma Root.fixed (a : D.Root k P X Y U q b) :
    D.FixedAt P (D.origins k X Y U) b 3 (.gate q) b := by
  obtain ⟨_,_,_,_,_,_,hg,hh,J⟩ := a
  exact J.fixed.spread (insert_subset (origin (double_of_twins J.left J.first) hg J.first.first)
    (singleton_subset_iff.mpr (origin (double_of_twins J.right J.second) hh J.second.first)))

lemma Root.extra (a : D.Root k P X Y U q b)
    (hv : v ∈ D.exits q) : (D.exits q).card ≤ 2 := by
  obtain ⟨_,_,_,_,_,_,_,_,J⟩ := a
  by_cases h : ∃ u ∈ D.exits q, v ≠ u
  · obtain ⟨u,hu,hn⟩ := h
    rw [J.two_users hv hu hn]
    exact card_le_two
  push Not at h
  exact (card_le_card (show D.exits q ⊆ {v} from fun _ hh => mem_singleton.mpr
    (h _ hh).symm)).trans (by simp)

lemma Root.stays (a : D.Root k P X Y U q b) (hr : D.Basin k P X Y U V)
    (he : Basin.homogeneous D V b) : Disjoint (D.exits q) U := by
  refine disjoint_right.mpr ?_
  intro g hg hh
  obtain ⟨i,hi,hg'⟩ := mem_biUnion.mp (hr.marked hg)
  obtain ⟨p,hp⟩ := hr.leaf_color he hg (Basin.origins_sub hi) hg'
  exact a.no_direct hr.toRegular (hr.direct hg) hh hp

lemma Arm.pair (a : D.Arm k X Y U q u b) :
    ∃ t ∈ U, D.Pair u (!b) (.gate q) (.gate t) := by
  obtain ⟨_,_,_,ht,_,_,_,hp⟩ := a
  exact ⟨_,ht,hp.swap⟩

lemma Arm.fixed (a : D.Arm k X Y U q u b) (hr : D.Rules P X Y)
    (h : D.FixedAt P (D.origins k X Y U) b d (.gate q) b) :
    D.FixedAt P (D.origins k X Y U) b (1+d+1) (.gate u) b := by
  obtain ⟨i,t,l,ht,hi,hl,⟨_,hp⟩,hu⟩ := a
  exact hu.constant hr (hp.force hr
    (D.raw _ _ (origin (double_of_twins hi hl) ht hl.first))) h

lemma Arm.no_extra (a : D.Arm k X Y U q u b) (hr : D.Basin k P X Y U V)
    (hv : v ∈ V) (hn : v ≠ q) : u ∉ D.exits v := by
  obtain ⟨t,ht,hp⟩ := a.pair
  intro h
  have hh := feeds h
  rw [hp.deps] at hh
  have hne := ne_of_mem_of_not_mem hv (disjoint_left.mp hr.disjoint ht)
  simp [hn,hne] at hh

lemma Arm.no_interposed (a : D.Arm k X Y U q u b) (hr : D.Basin k P X Y U V)
    (hv : q ∈ V) (hg : g ∈ U) (hu : u ∈ D.exits g) : g ∉ D.exits q := by
  obtain ⟨i,t,l,ht,hi,hl,⟨w,hw⟩,hp⟩ := a
  have hh := feeds hu
  rw [hp.deps] at hh
  have hne := ne_of_mem_of_not_mem hg (disjoint_right.mp hr.disjoint hv)
  have eq : g = t := by simpa [hne] using hh
  subst g
  intro he
  obtain ⟨_,hc⟩ := hr.toRules.two (safe_front (hr.direct ht)).clear.mass he hl.first (by simp)
  rw [hc.bit hw] at hc
  exact hr.no_feedthrough ((safe_front (hr.direct ht)).step hu).clear hc hp

end QGCT.Quantum.Residual.Frame
