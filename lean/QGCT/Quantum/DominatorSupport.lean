module

public import QGCT.Quantum.ConeBoundary
public import QGCT.Quantum.DominatorCover

/-!
# Deleting one wire and the laminar structure of exclusive inputs

Compute the full input support after removing an arbitrary wire v.
An input lost in this deletion can reach the given output only through
v. For a fixed output, the sets of lost inputs are nested or disjoint.
This statement allows arbitrary sharing and reconvergence.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Cone.Dominator

variable {n : ℕ} (C : Circuit signature n 1)

/-- Raw inputs still reaching w when v is deleted. -/
def residual (v : Wire n C.size) : Wire n C.size → Finset (Fin n)
  | .input i => if .input i = v then ∅ else {i}
  | .gate g => if .gate g = v then ∅ else
      univ.biUnion fun a => residual v ((C.program.lines g).wires a)
termination_by w => w.rank
decreasing_by exact C.program.rank_lt_of_lines_eq g rfl a

lemma residual_self (v : Wire n C.size) : residual C v v = ∅ := by
  cases v <;> simp [residual]

lemma residual_subset (v w : Wire n C.size) : residual C v w ⊆ inputs C w := by
  cases w with
  | input i =>
    rw [residual,inputs]
    split <;> simp
  | gate g =>
    rw [residual,inputs]
    split
    · exact empty_subset _
    intro i hi
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨a,ha,residual_subset v ((C.program.lines g).wires a) h⟩
termination_by w.rank
decreasing_by subst w; exact C.program.rank_lt_of_lines_eq g rfl a

lemma residual_mono (v : Wire n C.size) (p : C.Slot) (h : Wire.gate p.1 ≠ v) :
    residual C v (C.slotWire p) ⊆ residual C v (.gate p.1) := by
  rw [residual,ite_eq_right h]
  exact fun _ hi => mem_biUnion.mpr ⟨p.2,mem_univ _,hi⟩

/-- An exclusive input is in the deleted cone. Unless the deleted
wire itself is the output, it is earlier in the topological order. -/
lemma lost (v w : Wire n C.size) (i : Fin n) (hi : i ∈ inputs C w)
    (hl : i ∉ residual C v w) : i ∈ inputs C v ∧ (w = v ∨ v.rank < w.rank) := by
  by_cases he : w = v
  · exact ⟨he ▸ hi,Or.inl he⟩
  cases w with
  | input j =>
    rw [residual,ite_eq_right he] at hl
    rw [inputs] at hi
    exact (hl hi).elim
  | gate g =>
    rw [inputs] at hi
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hi
    have hr := C.program.rank_lt_of_lines_eq g rfl a
    obtain ⟨hv,hv'⟩ := lost v ((C.program.lines g).wires a) i ha
      (fun h => hl (residual_mono C v ⟨g,a⟩ he h))
    refine ⟨hv,Or.inr ?_⟩
    rcases hv' with heq | hlt
    · exact heq ▸ hr
    exact hlt.trans hr
termination_by w.rank
decreasing_by subst w; exact C.program.rank_lt_of_lines_eq g rfl a

/-- If a particular input reaches u while deletion of v cuts it off
from w, no surviving path into w can visit u. -/
lemma bypass (u v w : Wire n C.size) (i : Fin n) (hu : i ∈ residual C v u)
    (hw : i ∉ residual C v w) : residual C v w ⊆ residual C u w := by
  have hne : w ≠ u := by rintro rfl; exact hw hu
  cases w with
  | input j =>
    rw [residual,residual,ite_eq_right hne]
    split <;> simp
  | gate g =>
    by_cases he : Wire.gate g = v
    · rw [residual,ite_eq_left he]; exact empty_subset _
    intro j hj
    rw [residual,ite_eq_right he] at hj
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hj
    exact residual_mono C u ⟨g,a⟩ hne
      (bypass u v ((C.program.lines g).wires a) i hu
        (fun h => hw (residual_mono C v ⟨g,a⟩ he h)) ha)
termination_by w.rank
decreasing_by subst w; exact C.program.rank_lt_of_lines_eq g rfl a

def exclusive (w v : Wire n C.size) := inputs C w \ residual C v w

lemma exclusive_order (w u v : Wire n C.size) (hr : u.rank ≤ v.rank)
    (hd : ¬Disjoint (exclusive C w u) (exclusive C w v)) :
    exclusive C w u ⊆ exclusive C w v := by
  by_cases he : u = v
  · rw [he]
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hd
  obtain ⟨hs,hl⟩ := mem_sdiff.mp hi
  have hu := (lost C u w i hs hl).1
  have ha : i ∈ residual C v u := by
    by_contra hn
    exact (lost C v u i hu hn).2.elim he hr.not_gt
  have h := bypass C u v w i ha (mem_sdiff.mp hj).2
  exact sdiff_subset_sdiff_right _ h

/-- Include the empty deletion to cover wires with no predecessors. -/
def groups (w : Wire n C.size) :=
  insert (∅ : Finset (Fin n)) ((univ.filter fun v : Wire n C.size =>
    v.rank < w.rank).image (exclusive C w))

lemma mem_groups (w : Wire n C.size) (A : Finset (Fin n)) :
    A ∈ groups C w ↔ A = ∅ ∨ ∃ v, v.rank < w.rank ∧ exclusive C w v = A := by
  simp [groups]

lemma groups_subset (w : Wire n C.size) (A : Finset (Fin n)) (ha : A ∈ groups C w) :
    A ⊆ inputs C w := by
  rcases (mem_groups C w A).mp ha with rfl | ⟨v,_,rfl⟩
  · exact empty_subset _
  · exact sdiff_subset

theorem nested (w : Wire n C.size) : Nested (groups C w) := by
  intro A ha B hb
  rcases (mem_groups C w A).mp ha with rfl | ⟨u,_,rfl⟩
  · exact Or.inl (empty_subset _)
  rcases (mem_groups C w B).mp hb with rfl | ⟨v,_,rfl⟩
  · exact Or.inr (Or.inl (empty_subset _))
  by_cases hd : Disjoint (exclusive C w u) (exclusive C w v)
  · exact Or.inr (Or.inr hd)
  rcases le_total u.rank v.rank with h | h
  · exact Or.inl (exclusive_order C w u v h hd)
  exact Or.inr (Or.inl (exclusive_order C w v u h (fun he => hd he.symm)))

lemma remaining (w v : Wire n C.size) :
    inputs C w \ exclusive C w v = residual C v w := by
  rw [exclusive,sdiff_sdiff_right_self,inter_eq_right.mpr (residual_subset C v w)]

end QGCT.Quantum.Cone.Dominator
