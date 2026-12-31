module

public import QGCT.Gap.FullPairCut

/-!
# Four gates per eliminated primary

Consider the earliest successor of either complementary merger.
A negation propagates a forced bit, deleting a fourth gate. A
binary successor cannot read the other merger by absorption.
Its side input therefore has no access to either primary, so
sensitivity forces this successor to reproduce its parent.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {I : Finset (Bit n)} {D : Finset (Node n)} {g h j : Node n}
  {u v w f : Bit n} {s a : Bool}

theorem between (s a : Bool) (u v : Bit n) :
    join a (join s u v) (join (!s) u v) = join s u v ∨
    join a (join s u v) (join (!s) u v) = join (!s) u v := by
  by_cases he : a = s
  · subst a
    left
    funext x
    unfold join op
    cases s <;> cases u x <;> cases v x <;> rfl
  right
  funext x
  unfold join op
  cases s <;> cases a <;> cases u x <;> cases v x <;> first | rfl | contradiction

namespace Twins

variable (t : Twins I D g h s u v) (c : Critical I D f)
include t c

theorem distinct_child (hr : g.out ∈ j.args) : j ≠ g ∧ j ≠ h := by
  have h₁ := c.new t.hg
  have h₂ := c.no_adjacent t.hu t.hg t.hh t.first.left t.second.left
  exact ⟨by rintro rfl; contradiction,by rintro rfl; contradiction⟩

theorem not_negation (hj : j ∈ D) (hr : g.out ∈ j.args) : j ≠ .flip g.out := by
  rintro rfl
  obtain ⟨τ,hτ⟩ := c.independent.restrict t.hu s
  have hg := t.first.forced hτ
  have hf : Forced τ (Node.flip g.out).out := by
    obtain ⟨b,hb⟩ := hg
    exact ⟨!b,funext fun x => congrArg Bool.not (congrFun hb x)⟩
  obtain ⟨d,hd,he⟩ := c.next t.hu hτ hj hf
  obtain ⟨h₁,h₂⟩ := t.distinct_child c hr
  have h₃ := c.acyclic t.hg hj hr
  have h₄ : (Node.flip g.out).out ∉ h.args := by
    intro hu
    apply c.fresh hj
    left
    rw [t.second.1] at hu
    exact (show ({u,v} : Finset (Bit n)) ⊆ I from
      insert_subset_iff.mpr ⟨t.hu,singleton_subset_iff.mpr t.hv⟩) hu
  have hd' := c.third_unique t.hu hτ (hτ.forced.lost t.hg t.first.left)
    (hτ.forced.lost t.hh t.second.left) t.ne (hg.lost hj hr) h₁ h₂
    (hf.lost hd he) (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  exact c.new hj (hd'.symm ▸ he)

theorem not_together (hj : j ∈ D) (hp : Pair j a g.out w) : w ≠ h.out := by
  intro he
  apply c.new hj
  have h₁ := hp.left
  have h₂ := hp.right
  rw [he] at h₂
  have hm : j.out = g.out ∨ j.out = h.out := by
    rw [hp.2,he,t.first.2,t.second.2]
    exact between _ _ _ _
  rcases hm with h | h <;> rwa [h]

theorem impossible_child (hj : j ∈ D) (hr : g.out ∈ j.args)
    (he : ∀ w ∈ j.args, w ∈ Span I (D \ children D g h)) : False := by
  obtain ⟨a,w,hp⟩ := (describe hr).resolve_left (t.not_negation c hj hr)
  obtain ⟨h₁,h₂⟩ := t.distinct_child c hr
  have hm : ¬(u ∈ j.args ∨ v ∈ j.args) := fun h =>
    (t.direct c hj h).elim h₁ h₂
  have hwu : w ≠ u := fun e => hm (Or.inl (e ▸ hp.right))
  have hwv : w ≠ v := fun e => hm (Or.inr (e ▸ hp.right))
  have hw {x y} := t.before_child c (he w hp.right) hwu hwv
    (c.different hj hp).symm (t.not_together c hj hp) (x := x) (y := y)
  have hu : ∀ z, w z ≠ a := by
    intro z hz
    obtain ⟨x,_,hx,ha⟩ := c.independent.set_pair t.hu t.hv
      (c.different t.hg t.first) s (!s) z
    obtain ⟨y,hy,hh⟩ := c.independent.toggle t.hu x
    have hchange := t.successor c hj hr hx hy hh
    have h₃ : w x = a := (hw ha).trans hz
    have h₄ : w y = a := (hw (x := x) (y := y) (fun b hb h _ => hh _ hb h)).symm.trans h₃
    exact hchange (by simp [hp.2,join,h₃,h₄])
  have eq : j.out = g.out := by
    rw [hp.2,join_comm]
    exact funext fun x => ite_eq_right (hu x)
  exact c.new hj (eq.symm ▸ hr)

theorem impossible : False := by
  obtain ⟨b,hb,hr⟩ := t.has_next c
  have ht : (children D g h).Nonempty := ⟨b,mem_filter.mpr ⟨hb,Or.inl hr⟩⟩
  obtain ⟨j,hj,he⟩ := c.first ht (filter_subset _ _)
  obtain ⟨hj,h₀ | h₀⟩ := mem_filter.mp hj
  · exact t.impossible_child c hj h₀ he
  rw [children_comm] at he
  exact t.swap.impossible_child c hj h₀ he

end Twins

theorem no_critical (I : Finset (Bit n)) (D : Finset (Node n)) (f : Bit n) :
    ¬Critical I D f := by
  intro c
  obtain ⟨g,hg,s,u,v,hu,hv,hp⟩ := c.initial_pair c.active c.no_flip
  obtain ⟨b,hb,hne,he⟩ := c.companion hu hv hg hp
  exact Twins.impossible ⟨hu,hv,hg,hb,hne.symm,hp,he⟩ c

theorem four_lower (hi : Independent I) (hs : Sensitive I f) (hf : f ∈ Span I D) :
    4*(I.card-1) ≤ D.card := induction_lower no_critical hi hs hf

end QGCT.Gap.Slices.Full
