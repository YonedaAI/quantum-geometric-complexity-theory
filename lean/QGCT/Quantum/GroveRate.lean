module

public import QGCT.Quantum.GroveBatch

/-!
# Charging the inner and outer sets at one gate per signal

The enclosed components cost one gate per direct signal up to their
exception count and a term G/k. A premium escape preserves the unit
for the gate it reaches outside those components.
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

include f hm hc ht

lemma balance :
    4*(selected A).card+(refund A).card+(duplicate A).card+(premium A).card+
      (spent A).card+(crowded A).card+(inner A k t).card ≤
    C.size+(narrow A).card+(extra A).card+(leftovers A).card+
      (large C k).card+(transition A k t).card+1+(remainder A k t (directSet A)).card := by
  have hd : 2*(selected A).card ≤ (directSet A).card := (independent f).count
  have hh : (available A).card+(crowded A).card = (Reclaim.room A).card :=
    card_sdiff_add_card_eq_card (Pivotal.crowded_room f hm hc)
  have := wet_total A k t
  have := Pivotal.bonuses f hm hc
  have := reserved_count A
  have := Reclaim.partition f
  have := remainder_sum A k t (directSet A)
  have := wet_outer A k t
  have := premium_count f hc ht hm
  have := card_le_card (show billable A k t ⊆ narrow A from filter_subset _ _)
  unfold Tripod.inner
  omega

theorem rate :
    k*(4*(selected A).card+(refund A).card+(duplicate A).card+(premium A).card+
      (spent A).card+(crowded A).card) ≤
    k*(C.size+(narrow A).card+(extra A).card+(leftovers A).card+
      (large C k).card+(transition A k t).card+1+(terminals A k t).card)+C.size := by
  linarith only [Nat.mul_le_mul_left k (balance f hm hc ht),direct f k t]

end QGCT.Quantum.Grove
