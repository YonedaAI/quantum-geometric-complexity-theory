module

public import QGCT.Gap.FullCompanion

/-!
# The two complementary mergers have exclusive successors

Each merger is forced in one restriction, so each has a unique
successor. When the complementary merger is forced instead,
a change of a primary must pass through this successor. No
further direct readers of either primary remain.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {I : Finset (Bit n)} {D : Finset (Node n)} {g h j : Node n}
  {u v f : Bit n} {s : Bool}

structure Twins (I : Finset (Bit n)) (D : Finset (Node n))
    (g h : Node n) (s : Bool) (u v : Bit n) : Prop where
  hu : u ∈ I
  hv : v ∈ I
  hg : g ∈ D
  hh : h ∈ D
  ne : g ≠ h
  first : Pair g s u v
  second : Pair h (!s) u v

namespace Twins

variable (t : Twins I D g h s u v)
include t

theorem swap : Twins I D h g (!s) u v :=
  ⟨t.hu,t.hv,t.hh,t.hg,t.ne.symm,t.second,by rw [Bool.not_not]; exact t.first⟩

theorem reads : Readers D u g h := ⟨t.hg,t.hh,t.ne,t.first.left,t.second.left⟩

theorem direct (c : Critical I D f) {b : Node n} (hb : b ∈ D)
    (hr : u ∈ b.args ∨ v ∈ b.args) : b = g ∨ b = h := by
  by_cases hbg : b = g
  · exact Or.inl hbg
  right
  rcases hr with hu | hv
  · obtain ⟨_,hw⟩ := c.opposite t.hu t.hg t.first hb hu hbg
    exact c.unique_pair t.hu hb t.hh hw t.second
  obtain ⟨_,hw⟩ := c.opposite t.hv t.hg t.first.swap hb hv hbg
  exact c.unique_pair t.hv hb t.hh hw t.second.swap

theorem has_next (c : Critical I D f) : ∃ j ∈ D, g.out ∈ j.args := by
  obtain ⟨τ,hτ⟩ := c.independent.restrict t.hu s
  exact c.next t.hu hτ t.hg (t.first.forced hτ)

theorem successor (c : Critical I D f) (hj : j ∈ D) (hgj : g.out ∈ j.args)
    {x y : BitString n} (hv : v x = !s) (he : u x ≠ u y)
    (hh : ∀ w ∈ I, w ≠ u → w x = w y) : j.out x ≠ j.out y := by
  obtain ⟨τ,hτ⟩ := c.independent.restrict t.hu s
  have hfg : f ≠ g.out := by
    intro h
    exact c.output_free t.hu hτ (h.symm ▸ t.first.forced hτ)
  have hfu := c.sensitive.ne_input c.independent c.size t.hu
  have hne := c.different t.hg t.first
  have hv' : v y = !s := (hh _ t.hv hne.symm).symm.trans hv
  have hhe : h.out x = h.out y := by simp [t.second.2,join,hv,hv']
  obtain ⟨b,hb,hnot,hc,w,hw,hwe⟩ := cut (E := {u,g.out}) c.generates
    (by simp [hfu,hfg]) (fun w hw hw' => hh _ hw
      (fun e => hw' (mem_insert.mpr (Or.inl e)))) (c.sensitive _ t.hu x y he hh)
  simp only [mem_insert,mem_singleton] at hwe
  rcases hwe with rfl | rfl
  · rcases t.direct c hb (Or.inl hw) with rfl | rfl
    · exact (hnot (by simp)).elim
    exact (hc hhe).elim
  rwa [c.unique_next t.hu t.reads hτ (t.first.forced hτ) hj hgj hb hw]

end Twins

def children (D : Finset (Node n)) (g h : Node n) :=
  D.filter fun b => g.out ∈ b.args ∨ h.out ∈ b.args

theorem children_comm (D : Finset (Node n)) (g h : Node n) :
    children D g h = children D h g := by simp [children,or_comm]

theorem Twins.before_child (t : Twins I D g h s u v) (c : Critical I D f)
    {w : Bit n} (hw : w ∈ Span I (D \ children D g h)) (hw₁ : w ≠ u) (hw₂ : w ≠ v)
    (hw₃ : w ≠ g.out) (hw₄ : w ≠ h.out)
    {x y : BitString n} (hxy : ∀ z ∈ I, z ≠ u → z ≠ v → z x = z y) : w x = w y := by
  apply agree (E := {u,v,g.out,h.out}) hw (by simp [hw₁,hw₂,hw₃,hw₄])
  · intro z hz hn
    simp at hn
    exact hxy _ hz hn.1 hn.2.1
  intro b hb hne z hz hze
  obtain ⟨hb,hb'⟩ := mem_sdiff.mp hb
  simp only [mem_insert,mem_singleton] at hze
  have hbc : u ∈ b.args ∨ v ∈ b.args := by
    rcases hze with rfl | rfl | rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
    · exact (hb' (mem_filter.mpr ⟨hb,Or.inl hz⟩)).elim
    exact (hb' (mem_filter.mpr ⟨hb,Or.inr hz⟩)).elim
  rcases t.direct c hb hbc with rfl | rfl <;> exact (hne (by simp)).elim

end QGCT.Gap.Slices.Full
