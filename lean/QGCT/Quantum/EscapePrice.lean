module

public import QGCT.Quantum.EscapeInner
public import QGCT.Quantum.EscapeBonus

/-!
# A combined charge for direct readers and their escaping signals

The outer slots pay once for each retained output, while the inner slots obey a separate count for merges. The two counts use disjoint destinations. This adds one unit for each selected label and two for each extra label forced to escape.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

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

include f hm hc

theorem price (ht : 2*(k+1)^t+2 < m) :
    11*(selected A).card+4*((refund A).card+(duplicate A).card)+2*(premium A).card+
      3*(spent A).card+3*(crowded A).card ≤
    3*C.size+3*((narrow A).card+(extra A).card+(leftovers A).card+
      (large C k).card+(transition A k t).card+1) := by
  have hd : 2*(selected A).card ≤ (directSet A).card := (independent f).count
  have hh : (available A).card+(crowded A).card = (Reclaim.room A).card :=
    card_sdiff_add_card_eq_card (Pivotal.crowded_room f hm hc)
  have hu : (outer A k t).card+(layer A k t).card = (available A).card :=
    card_sdiff_add_card_eq_card layer_sub
  have := Pivotal.bonuses f hm hc
  have := reserved_count A
  have := Reclaim.partition f
  have := remainder_sum A k t (directSet A)
  have := remainder_sum A k t (reserved A)
  have := inner_direct f k t
  have := inner_joint f k t
  have := outer_count A k t
  have := surviving_count f hc ht
  have := premium_count f hc ht hm
  omega

end QGCT.Quantum.Escape
