module

public import QGCT.Quantum.GroveShape

/-!
# Fixing every value inside a saturated component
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

variable {v : BitString (m*m)}

abbrev core (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y : Fin C.size) :=
  rows A k t y ∪ block A k t y

lemma force_block (hy : y ∈ terminals A k t)
    (fix : ∀ g, Leaf A k t y g → Preset C v (owners A k t y) (.gate g) (bit C g)) :
    ∀ r ∈ block A k t y, Redundant C v (owners A k t y) r ∧
      ∃ c, Preset C v (owners A k t y) (.gate r) c := by
  let X := owners A k t y
  have marking (r) (hr : r ∈ block A k t y) :
      Redundant C v X r ∧ ∃ c, Preset C v X (.gate r) c := by
    induction r using WellFounded.induction (measure Fin.val).wf with
    | h r ih =>
      have one (p) (hp : p ∈ directSet A ∪ block A k t y) (e : Feeds C p r) :
          ∃ b, Preset C v X (.gate p) b := by
        rcases mem_union.mp hp with h|h
        · exact ⟨_,fix p ⟨h,r,hr,e⟩⟩
        exact (ih p (before e) h).2
      obtain ⟨p,hp,q,hq,ep,eq,hpair⟩ := both hy hr
      obtain ⟨v,hv⟩ := one p hp ep
      obtain ⟨w,hw⟩ := one q hq eq
      exact ⟨hv.saved ep,_,hv.pair hw hpair⟩

  exact marking

end QGCT.Quantum.Grove
