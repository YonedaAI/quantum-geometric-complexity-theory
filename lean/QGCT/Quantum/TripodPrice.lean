module

public import QGCT.Quantum.TripodCount
public import QGCT.Quantum.TripodCombine

/-!
# The combined reader price with a terminal allowance

The enclosed slot count has an allowance only for terminals receiving a direct reader and a two-reader merge. It yields fifteen units for each selected label against four per gate.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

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

include f hm hc

theorem price (ht : 2*(k+1)^t+2 < m) :
    15*(selected A).card+5*((refund A).card+(duplicate A).card)+3*(premium A).card+
      4*(spent A).card+8*(crowded A).card+4*(paid A).card+(spare A k t).card ≤
    4*C.size+4*((billable A k t).card+(extra A).card+(leftovers A).card+
      (large C k).card+(transition A k t).card+1)+(terminals A k t).card := by
  have hd : 2*(selected A).card ≤ (directSet A).card := (independent f).count
  have hh : (available A).card+(crowded A).card = (Reclaim.room A).card :=
    card_sdiff_add_card_eq_card (Pivotal.crowded_room f hm hc)
  have := wet_total A k t
  have := dry_count f hm hc
  have := Pivotal.bonuses f hm hc
  have := reserved_count A
  have := Reclaim.partition f
  have := remainder_sum A k t (directSet A)
  have := remainder_sum A k t (reserved A)
  have he := terminal_cost f k t
  unfold inner at he
  have := wet_outer A k t
  have := spare_count f hm hc ht
  have := premium_count f hc ht hm
  omega

end QGCT.Quantum.Tripod
