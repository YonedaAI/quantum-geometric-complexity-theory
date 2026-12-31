module

public import QGCT.Gap.MaskReaders

/-!
# A three-or-four gate dichotomy for XOR masking

Either a chosen setting refunds three binary gates, or the other
setting refunds four. In the latter case both initial readers are
fixed, and two separate exits or a common exit and its successor
supply the last two refunds.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Xor

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open BooleanSemantics

variable {f : Wire n} {p : Program signature (n+1) k}
  {t u w : Tap (n+1)} {v : Wire (n+1)} {c : Bool}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

theorem count_three (ht : Reader p t) (hu : Reader p u) (he : t.out ≠ u.out)
    (hw : w ∈ losses (pin c) p) (hwt : w.out ≠ t.out) (hwu : w.out ≠ u.out) :
    3 ≤ (losses (pin c) p).card := by
  have hs : ({w,t,u} : Finset (Tap (n+1))) ⊆ losses (pin c) p := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hw,ht.loss c,hu.loss c⟩
  simpa [ne_of_apply_ne Tap.out he,ne_of_apply_ne Tap.out hwt,
    ne_of_apply_ne Tap.out hwu] using card_le_card hs

theorem via_loss (hw : w ∈ taps p) (hn : w.out ≠ fun _ => false)
    (hr : w.reads v) (hf : Flat (pin c) v) : w ∈ losses (pin c) p := by
  refine mem_filter.mpr ⟨hw,hn,?_⟩
  rcases hr with rfl|rfl
  · exact Or.inl hf
  exact Or.inr hf

structure Exit (p : Program signature (n+1) k) (t u w : Tap (n+1)) : Prop where
  mem : w ∈ taps p
  nonzero : w.out ≠ fun _ => false
  left : w.out ≠ t.out
  right : w.out ≠ u.out
  reads : w.reads t.out

theorem escape (hp : Target p) (ht : Reader p t) (hu : Reader p u) (he : t.out ≠ u.out)
    (hs : (losses (pin c) p).card < 3) : Flat (pin (!c)) t.out ∧ ∃ w, Exit p t u w := by
  obtain ⟨x,hx⟩ := hu.misses
  obtain ⟨w,hw,ha⟩ := hp x {source 0,t.out,u.out} (mem_insert_self _ _) (by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨c,source_flat c⟩
    · exact ht.side
    exact hu.side)
  have hwt : w.out ≠ t.out := fun h => ha.fresh (by simp [h])
  have hwu : w.out ≠ u.out := fun h => ha.fresh (by simp [h])
  have hn (hl : w ∈ losses (pin c) p) : False :=
    (not_lt_of_ge (count_three ht hu he hl hwt hwu)) hs
  obtain ⟨v,hv,hr,hv'⟩ := ha.via
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · exact (hn (via_loss hw ha.nonzero hr (source_flat c))).elim
  · refine ⟨?_,w,hw,ha.nonzero,hwt,hwu,hr⟩
    obtain ⟨d,hd⟩ := ht.side
    have hne : d ≠ c := fun h => hn (via_loss hw ha.nonzero hr (h ▸ hd))
    have hd' : d = !c := by cases d <;> cases c <;> simp_all
    rwa [hd'] at hd
  exact (hx hv').elim

theorem flat_pair (hw : w ∈ taps p) (hr : w.reads t.out) (hs : w.reads u.out)
    (he : t.out ≠ u.out) (ht : Flat (pin c) t.out) (hu : Flat (pin c) u.out) :
    Flat (pin c) w.out := by
  intro x
  by_contra hh
  have hm := (valid hw).2.1 _ _ hh
  rcases hr with h|h <;> rcases hs with k|k
  · exact he (h.trans k.symm)
  · rw [← h,← k] at hm
    exact hm.elim (· (ht x)) (· (hu x))
  · rw [← h,← k] at hm
    exact hm.elim (· (hu x)) (· (ht x))
  exact he (h.trans k.symm)

theorem fourth (ht : Reader p t) (hu : Reader p u) (he : t.out ≠ u.out)
    (hw : w ∈ losses (pin c) p) (hwt : w.out ≠ t.out) (hwu : w.out ≠ u.out)
    {z : Tap (n+1)} (hz : z ∈ losses (pin c) p) (hzt : z.out ≠ t.out)
    (hzu : z.out ≠ u.out) (hne : z ≠ w) : 4 ≤ (losses (pin c) p).card := by
  have hs : ({z,w,t,u} : Finset (Tap (n+1))) ⊆ losses (pin c) p := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hz,hw,ht.loss c,hu.loss c⟩
  simpa [ne_of_apply_ne Tap.out he,ne_of_apply_ne Tap.out hwt,ne_of_apply_ne Tap.out hwu,
    ne_of_apply_ne Tap.out hzt,ne_of_apply_ne Tap.out hzu,hne] using card_le_card hs

theorem dichotomy (hp : Target p) (c : Bool) :
    3 ≤ (losses (pin c) p).card ∨ 4 ≤ (losses (pin (!c)) p).card := by
  by_cases hs : 3 ≤ (losses (pin c) p).card
  · exact Or.inl hs
  right
  obtain ⟨t,u,ht,hu,he⟩ := hp.pair
  obtain ⟨ft,w,hw⟩ := escape hp ht hu he (lt_of_not_ge hs)
  obtain ⟨fu,z,hz⟩ := escape hp hu ht he.symm (lt_of_not_ge hs)
  have hwl := via_loss hw.mem hw.nonzero hw.reads ft
  by_cases hne : z = w
  · subst z
    have fw := flat_pair hw.mem hw.reads hz.reads he ft fu
    let E : Finset (Wire (n+1)) := {source 0,t.out,u.out,w.out}
    have hb (v) (hv : v ∈ E) : Flat (pin (!c)) v := by
      simp only [E,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl
      · exact source_flat _
      · exact ft
      · exact fu
      exact fw
    obtain ⟨z,hz,ha⟩ := hp (ground n) E (mem_insert_self _ _)
      (fun v hv => ⟨_,hb v hv⟩)
    have hl := ha.loss hz (fun v hv _ => hb v hv)
    have hn := ha.fresh
    simp only [E,mem_insert,mem_singleton,not_or] at hn
    exact fourth ht hu he hwl hw.left hw.right hl hn.2.1 hn.2.2.1
      (ne_of_apply_ne Tap.out hn.2.2.2)
  exact fourth ht hu he hwl hw.left hw.right
    (via_loss hz.mem hz.nonzero hz.reads fu) hz.right hz.left hne

end QGCT.Gap.PairTests.Isolation.Xor
