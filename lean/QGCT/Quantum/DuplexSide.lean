module

public import QGCT.Quantum.DuplexCut
public import QGCT.Quantum.ConeGrowth

/-!
# The smaller of the supports entering a gate

A crossing in the unary-response cut involves two consecutive gates.
At least one argument of the first gate avoids the query set. Every
argument of the second gate meets it. Thus the relevant scales are
the smaller argument supports, even for very unbalanced gates.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Cone.Duplex

variable {n : ℕ} (C : Circuit signature n 1)

def children : Wire n C.size → Finset (Wire n C.size)
  | .input _ => ∅
  | .gate g => args C g

lemma child_count (w : Wire n C.size) : (children C w).card ≤ 2 := by
  cases w with
  | input i => simp [children]
  | gate g => exact card_args C g

/-- The minimum size of any argument cone. Use a floor of one for
input wires and constants. -/
def side (w : Wire n C.size) : ℕ :=
  if h : (children C w).Nonempty then
    ((children C w).image (span C)).min' (h.image _) else 1

lemma attained (w : Wire n C.size) (h : (children C w).Nonempty) :
    ∃ v ∈ children C w, span C v = side C w := by
  rw [side,dite_eq_left h]
  exact mem_image.mp (min'_mem _ _)

lemma side_le (w v : Wire n C.size) (h : v ∈ children C w) :
    side C w ≤ span C v := by
  rw [side,dite_eq_left (show (children C w).Nonempty from ⟨_,h⟩)]
  exact min'_le _ _ (mem_image_of_mem _ h)

lemma positive_side (w : Wire n C.size) : 0 < side C w := by
  by_cases h : (children C w).Nonempty
  · obtain ⟨v,_,hv⟩ := attained C w h
    rw [← hv,span]
    exact Nat.lt_of_succ_le (le_max_left 1 _)
  · simp [side,h]

lemma active_target {Q : Finset (Fin n)} {p : C.Slot}
    (hp : p ∈ crossings C Q) (v : Wire n C.size) (hv : v ∈ children C (.gate p.1)) :
    ¬ Disjoint (inputs C v) Q := ((remote_iff C Q p.1).mp (mem_filter.mp hp).2.2).2 v hv

lemma free_source {Q : Finset (Fin n)} {p : C.Slot}
    (hp : p ∈ crossings C Q) :
    ∃ v ∈ children C (C.slotWire p), Disjoint (inputs C v) Q := by
  have ha := active_target C hp _ (slot_in (C := C) p)
  have ho := (mem_filter.mp hp).2.1
  cases hw : C.slotWire p with
  | input i =>
    rw [hw,inputs,disjoint_singleton_left] at ha
    rw [hw] at ho
    exact (ha (mem_compl.mp (of_decide_eq_true ho))).elim
  | gate g =>
    rw [hw] at ho ha
    by_contra! hf
    exact (local_iff C Q g).mp ho ⟨ha,hf⟩

/-- Bound only the growth of the smaller argument between consecutive
gates. The full cone can jump by an arbitrarily large factor. -/
def Regular (d : C.Slot → ℕ) : Prop :=
  ∀ p : C.Slot, side C (.gate p.1) ≤ side C (C.slotWire p) * 2^(d p)

lemma side_bound {d : ℕ} (h : Expands C (fun _ => d)) (w : Wire n C.size) :
    span C w ≤ side C w * 2^d := by
  have h₀ : 1 ≤ side C w * 2^d := Nat.mul_pos (positive_side C w) (by positivity)
  cases w with
  | input i => simpa [span,inputs] using h₀
  | gate g =>
    by_cases hn : (children C (.gate g)).Nonempty
    · obtain ⟨v,hv,he⟩ := attained C _ hn
      obtain ⟨p,hp,hw⟩ := slot_of_mem (C := C) (g := g) hv
      rw [← he,← hw,← hp]
      exact h p
    · have hz : inputs C (.gate g) = ∅ := by
        rw [inputs]
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨a,_,_⟩ := mem_biUnion.mp hi
        exact hn ⟨_,slot_in (C := C) ⟨g,a⟩⟩
      simpa [span,hz] using h₀

theorem of_expands {d : ℕ} (h : Expands C (fun _ => d)) :
    Regular C (fun _ => d) :=
  fun p => (side_le C _ _ (slot_in (C := C) p)).trans (side_bound C h _)

end QGCT.Quantum.Cone.Duplex
