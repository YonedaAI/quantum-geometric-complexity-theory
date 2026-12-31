module

public import QGCT.Quantum.GroveSelect

/-!
# The exact saving on one connected component

Every branch uses the same leaf assignment. For d direct labels we
pay for 2d readers, d−1 internal gates and two further gates. This is
one more saving than the usual three per label.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Grove

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

open QGCT.Quantum.Tripod (inner open_layer Preset Redundant)
open QGCT.Quantum.Basin (block peaks links piece_sub connected joined
  separate unique same in_layer not_reserved Leaf Owner Core leaves owners rows
  mem_leaves mem_owners rows_core rows_direct leaves_rows)

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

namespace Choice

variable (D : Choice A k t)

include f

lemma active (hy : y ∈ terminals A k t) (hg : g ∈ D.payment y) : OpenGate A g := by
  rcases mem_union.mp hg with h|h
  · rcases mem_union.mp h with h'|h'
    · exact Reclaim.clear f (mem_union_left _ (rows_direct h'))
    exact open_layer (in_layer h')
  obtain ⟨r,hr⟩ := D.bonus _ hy _ h
  exact (hr.valid f hy).1

include hc ht

theorem count (hy : y ∈ terminals A k t) :
    (D.payment y).card = 3*(owners A k t y).card+1 := by
  have hd : Disjoint (core A k t y) (D.ends y) := by
    apply disjoint_right.mpr
    intro g hg
    obtain ⟨r,e⟩ := D.bonus _ hy _ hg
    exact (e.valid f hy).2
  have he : Disjoint (rows A k t y) (block A k t y) :=
    disjoint_left.mpr fun _ hr hb => not_reserved hb (mem_union_left _ (rows_direct hr))
  rw [payment,card_union_of_disjoint hd,core,card_union_of_disjoint he,
    rows_size f hc ht hy,owners_size f hc ht hy,D.two _ hy]
  omega

include D in
theorem refundable (hy : y ∈ terminals A k t) :
    ∃ v, ∀ g ∈ D.payment y, Redundant C v (owners A k t y) g := by
  obtain ⟨v,hv⟩ := Basin.leaf_assignment (k:=k) (t:=t) f hc ht y
  have force := force_block hy hv
  refine ⟨v,?_⟩
  intro g hg
  rcases mem_union.mp hg with h|h
  · rcases mem_union.mp h with h'|h'
    · obtain ⟨i,hi,ei⟩ := mem_first.mp h'
      exact (Tripod.preset_input C hi (show v i = v i from rfl)).saved ei
    exact (force _ h').1
  obtain ⟨_,he⟩ := D.bonus _ hy _ h
  obtain ⟨_,top⟩ := (force _ (in_block hy)).2
  exact he.redundant top

end Choice

end QGCT.Quantum.Grove
