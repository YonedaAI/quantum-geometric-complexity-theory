module

public import QGCT.Gap.PromiseReaders

/-!
# Pinning an XOR bit on the promised rows

Charge the two first readers. A budget of less than
three on one side forces two additional credits on
the other. A common successor is charged together
with the gate leaving its now constant region.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Xor
open BooleanSemantics

variable {ρ : BitString n → BitString n} {c b : Bool}
  {p : Program signature (n+1) k} {t u w : Tap (n+1)} {v : Wire (n+1)}

theorem through (hw : w ∈ taps p) (hn : w.out ≠ fun _ => false)
    (hr : w.reads v) (hf : Flat (pinAt ρ c) v) : w ∈ Xor.losses (pinAt ρ c) p := by
  refine mem_filter.mpr ⟨hw,hn,?_⟩
  rcases hr with rfl|rfl
  · exact Or.inl hf
  exact Or.inr hf

theorem Port.beyond (ht : Port ρ p t) (hu : Port ρ p u) (he : t.out ≠ u.out)
    {S : Finset (Tap (n+1))} (hs : S ⊆ Xor.losses (pinAt ρ c) p)
    (hl : t ∉ S) (hr : u ∉ S) :
    S.card + 2 ≤ (Xor.losses (pinAt ρ c) p).card := by
  have hh : insert t (insert u S) ⊆ Xor.losses (pinAt ρ c) p :=
    insert_subset_iff.mpr ⟨ht.loss _,insert_subset_iff.mpr ⟨hu.loss _,hs⟩⟩
  have h := card_le_card hh
  simp [ne_of_apply_ne Tap.out he,hl,hr] at h
  omega

theorem second (hv : Toggles ρ v) (hp : v ∈ available interpretation p)
    (ht : Port ρ p t) (hu : Port ρ p u) (he : t.out ≠ u.out)
    (hs : (Xor.losses (pinAt ρ c) p).card < 3) :
    Flat (pinAt ρ (!c)) t.out ∧ ∃ w, Xor.Exit p t u w := by
  obtain ⟨x,hx⟩ := hu.misses
  let E := insert t.out (insert u.out (aliases ρ))
  obtain ⟨w,hw,ha⟩ := hv.cut hp x E (fun _ h => mem_insert_of_mem (mem_insert_of_mem h)) (by
      intro z hz
      simp only [E,mem_insert,mem_aliases] at hz
      rcases hz with rfl|rfl|hz
      · exact ht.side
      · exact hu.side
      exact ⟨c,hz.flat c⟩)
  have hwt : w.out ≠ t.out := fun h => ha.fresh (by simp [E,h])
  have hwu : w.out ≠ u.out := fun h => ha.fresh (by simp [E,h])
  have hn (hl : w ∈ Xor.losses (pinAt ρ c) p) : False := by
    have h := ht.beyond hu he (singleton_subset_iff.mpr hl)
      (by simp [ne_of_apply_ne Tap.out hwt.symm]) (by simp [ne_of_apply_ne Tap.out hwu.symm])
    rw [card_singleton] at h
    omega
  obtain ⟨z,hz,hr,hz'⟩ := ha.via
  simp only [E,mem_insert,mem_aliases] at hz
  rcases hz with rfl|rfl|hz
  · refine ⟨?_,w,hw,ha.nonzero,hwt,hwu,hr⟩
    obtain ⟨d,hd⟩ := ht.side
    have hne : d ≠ c := fun h => hn (through hw ha.nonzero hr (h ▸ hd))
    have hd' : d = !c := by cases d <;> cases c <;> simp_all
    rwa [hd'] at hd
  · exact (hx hz').elim
  exact (hn (through hw ha.nonzero hr (hz.flat c))).elim

theorem constant_pair (hw : w ∈ taps p) (hr : w.reads t.out) (hs : w.reads u.out)
    (he : t.out ≠ u.out) (ht : Flat (pinAt ρ c) t.out) (hu : Flat (pinAt ρ c) u.out) :
    Flat (pinAt ρ c) w.out := by
  intro x
  by_contra hh
  have hm := (Xor.valid hw).2.1 _ _ hh
  rcases hr with h|h <;> rcases hs with k|k
  · exact he (h.trans k.symm)
  · rw [← h,← k] at hm
    exact hm.elim (· (ht x)) (· (hu x))
  · rw [← h,← k] at hm
    exact hm.elim (· (hu x)) (· (ht x))
  exact he (h.trans k.symm)

theorem Toggles.dichotomy (hv : Toggles ρ v) (hp : v ∈ available interpretation p)
    (c : Bool) :
    3 ≤ (Xor.losses (pinAt ρ c) p).card ∨ 4 ≤ (Xor.losses (pinAt ρ (!c)) p).card := by
  by_cases hs : 3 ≤ (Xor.losses (pinAt ρ c) p).card
  · exact Or.inl hs
  right
  obtain ⟨t,u,ht,hu,he⟩ := hv.pair hp
  obtain ⟨ft,w,hw⟩ := second hv hp ht hu he (lt_of_not_ge hs)
  obtain ⟨fu,z,hz⟩ := second hv hp hu ht he.symm (lt_of_not_ge hs)
  have hwl := through hw.mem hw.nonzero hw.reads ft
  suffices hh : ∃ y, y ∈ Xor.losses (pinAt ρ (!c)) p ∧
      y.out ≠ t.out ∧ y.out ≠ u.out ∧ y ≠ w by
    obtain ⟨y,hy,hy₁,hy₂,hy₃⟩ := hh
    have hs : ({y,w} : Finset (Tap (n+1))) ⊆ Xor.losses (pinAt ρ (!c)) p :=
      insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hwl⟩
    have hh := ht.beyond hu he hs
      (by simp [ne_of_apply_ne Tap.out hy₁.symm,ne_of_apply_ne Tap.out hw.left.symm])
      (by simp [ne_of_apply_ne Tap.out hy₂.symm,ne_of_apply_ne Tap.out hw.right.symm])
    simpa [hy₃] using hh
  by_cases hne : z = w
  · subst z
    have fw := constant_pair hw.mem hw.reads hz.reads he ft fu
    let E := insert t.out (insert u.out (insert w.out (aliases ρ)))
    have hb (y) (hy : y ∈ E) : Flat (pinAt ρ (!c)) y := by
      simp only [E,mem_insert,mem_aliases] at hy
      rcases hy with rfl|rfl|rfl|hy
      · exact ft
      · exact fu
      · exact fw
      exact hy.flat _
    obtain ⟨z,hz,ha⟩ := hv.cut hp (ground n) E
      (fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h)))
      (fun y hy => ⟨_,hb y hy⟩)
    have hn := ha.fresh
    simp only [E,mem_insert,not_or] at hn
    exact ⟨z,ha.loss hz (fun y hy _ => hb y hy),hn.1,hn.2.1,ne_of_apply_ne Tap.out hn.2.2.1⟩
  exact ⟨z,through hz.mem hz.nonzero hz.reads fu,hz.right,hz.left,hne⟩

end QGCT.Gap.PairTests.Isolation.Promise
