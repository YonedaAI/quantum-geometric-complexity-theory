module

public import QGCT.Swap.Separation

/-!
# A common witness coordinate system for all three selector positions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach Calibrated)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

theorem offset (v : BitString d) (i : ℕ) :
    (expand v i).vars = liftName (width d) i :: (expand v 1).vars.tail := rfl

theorem pointer (u : BitString d) {i : ℕ} (hi : lane i) (j : Fin d) :
    (expand u i).vars.idxOf (liftName (width d) (data d j)) =
     ((expand u 1).vars.tail.idxOf (liftName (width d) (data d j))).succ := by
  have hn : i ≠ data d j := by
    have hu := Catalog.Split.Parity.gap d
    unfold lane at hi
    unfold data
    omega
  rw [offset u i,List.idxOf_cons_ne _ ((Triples.addr_inj _).ne hn)]

theorem across {u v : BitString d} {w : BitString n} {i l : ℕ}
    (hi : lane i) (hl : lane l)
    (hu : Relay.row n (word u i) w = true) (hv : Relay.row n (word v l) w = true) :
    u = v := by
  funext j
  rw [← entry hu j,← entry hv j,SAT.assignment,SAT.assignment,pointer u hi,
    pointer v hl,names u v 1]
end QGCT.Swap
