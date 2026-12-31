module

public import QGCT.Gap.PairRigidFork

/-!
# Every change must traverse one complete branch

A change whose only possible source is a specified input
must pass through both gates of one branch. The proof
uses a minimum-rank changing wire outside the input and
its two immediate users.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Net

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {α : Type} [DecidableEq α]
variable {I : Finset α} {R : α → α → α → Prop} {P : Net I R} {u x y z r : α}

variable {H : Finset α}

variable {d e : α} {E : α → Prop}

theorem Unique.not_output (h : P.Unique x y) (ht : P.Trimmed r) : x ≠ r := by
  rintro rfl
  exact (P.lower h.gate h.edge).not_ge (ht.maximal h.gate)

theorem Arm.port_other (hs : H ⊆ I) (A : P.Arm H x d) (B : P.Arm H x e) (hne : d ≠ e) :
    A.port ≠ B.port := by
  intro hp
  have ha := B.inputEdge.edge
  rw [← hp] at ha
  have he := A.inputEdge.only B.outer B.inputEdge.gate ha
  have hd := B.privateEdge.edge
  rw [he,A.args_outer,mem_insert,mem_singleton] at hd
  have hne' : e ≠ A.port := by
    intro h
    have he : A.port ∈ P.exterior := h ▸ B.inner
    exact P.fresh _ (mem_exterior.mp he).1 (hs A.primary)
  exact hne (hd.resolve_right hne').symm

theorem Arm.path (A : P.Arm H x d) (B : P.Arm H x e)
    (ht : P.Trimmed r) (hr : r ∉ I) (hx : x ∈ I) (hu : P.users x = {d,e})
    (ho : P.Origin x E) (he : E r) :
    E d ∧ E A.outer ∨ E e ∧ E B.outer := by
  let D := P.all.filter fun w => E w ∧ w ≠ x ∧ w ≠ d ∧ w ≠ e
  have hh : r ∈ D := mem_filter.mpr ⟨ht.output,he,fun h => hr (h.symm ▸ hx),
    (A.privateEdge.not_output ht).symm,(B.privateEdge.not_output ht).symm⟩
  obtain ⟨z,hz,hm⟩ := D.exists_min_image P.rank ⟨r,hh⟩
  obtain ⟨hw,hr,hx',hd,he⟩ := mem_filter.mp hz
  have hg := (P.mem_all.mp hw).resolve_left fun hi => hx' (ho.input _ hi hr)
  obtain ⟨y,hy,hv⟩ := ho.gate _ hg hr
  have hn : y ≠ x := by
    intro h
    have hu' : z ∈ P.users x := mem_users.mpr ⟨hg,h ▸ hy⟩
    rw [hu,mem_insert,mem_singleton] at hu'
    exact he (hu'.resolve_left hd)
  by_cases hy' : y = d
  · subst y
    have hu := A.privateEdge.only z hg hy
    exact Or.inl ⟨hv,hu ▸ hr⟩
  by_cases hy'' : y = e
  · subst y
    have hu := B.privateEdge.only z hg hy
    exact Or.inr ⟨hv,hu ▸ hr⟩
  exact ((P.lower hg hy).not_ge
    (hm _ (mem_filter.mpr ⟨P.source hg hy,hv,hn,hy',hy''⟩))).elim

end QGCT.Gap.Net
