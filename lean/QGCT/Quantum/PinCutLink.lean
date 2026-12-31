module

public import QGCT.Quantum.EscapeTruth
public import QGCT.Quantum.SurplusPair

/-!
# An input forced through a specified gate by one pin

The private reader may have a long, data-dependent second operand. The gate that receives its output is the sole recipient, but its own reuse is unrestricted. The blocked readings require no uniform path or depth assumption.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.PinCut

open QGCT.Quantum.Escape (sig congr_gate)

variable {n : ℕ} {C : Circuit signature n 1} {i j l u v w : Fin n}
  {p q r s g h : Fin C.size} {b c : Bool} {x y : BitString n}


/-- The label i has a private reader p feeding only g.
Every other reading is blocked by setting u to b. -/
structure Link (C : Circuit signature n 1) (i u : Fin n) (b : Bool) (p g : Fin C.size) : Prop where
  different : i ≠ u
  reads : Reads C i p
  feed : Feeds C p g
  sole : Sole C p g
  not_out : C.outputs 0 ≠ .gate p
  blocked : ∀ d, Reads C i d → d ≠ p → ∀ x y : BitString n,
    x u = b → y u = b → sig C d x = sig C d y

namespace Link

variable (L : Link C i u b p g)
include L

lemma before_gate (hx : x u = b) (hy : y u = b) (eq : ∀ t, t ≠ i → x t = y t)
    (h : Fin C.size) (ht : h < g) (hn : h ≠ p) : sig C h x = sig C h y := by
  by_cases he : Reads C i h
  · exact L.blocked _ he hn _ _ hx hy
  apply congr_gate
  intro z hz
  cases z with
  | input j => exact eq _ fun e => he (e ▸ hz)
  | gate r =>
    have hr := before hz
    exact before_gate hx hy eq r (hr.trans ht) (fun e => ht.ne (L.sole _ (e ▸ hz)))
termination_by h.val
decreasing_by omega

/-- After pinning, knowing g suffices to predict the output, even
when both varying inputs can change simultaneously. -/
lemma after_gate (M : Link C j v c q g)
    (hx : x u = b) (hy : y u = b) (hx' : x v = c) (hy' : y v = c)
    (eq : ∀ t, t ≠ i → t ≠ j → x t = y t) (hg : sig C g x = sig C g y)
    (h : Fin C.size) (hp : h ≠ p) (hq : h ≠ q) : sig C h x = sig C h y := by
  by_cases he : Reads C i h
  · exact L.blocked _ he hp _ _ hx hy
  by_cases he' : Reads C j h
  · exact M.blocked _ he' hq _ _ hx' hy'
  by_cases ht : h = g
  · subst h
    exact hg
  apply congr_gate
  intro z hz
  cases z with
  | input l => exact eq _ (fun e => he (e ▸ hz)) (fun e => he' (e ▸ hz))
  | gate r =>
    have hr := before hz
    exact after_gate M hx hy hx' hy' eq hg r
      (fun e => ht (L.sole _ (e ▸ hz))) (fun e => ht (M.sole _ (e ▸ hz)))
termination_by h.val
decreasing_by omega

lemma passes (M : Link C j v c q g)
    (hij : p ≠ q) {d : Bool} (N : Link C l w d r h) (hpr : p ≠ r) (hqr : q ≠ r)
    (ht : g ≤ h) (hx : x w = d) (hy : y w = d) (eq : ∀ t, t ≠ l → x t = y t) :
    sig C g x = sig C g y := by
  have hl : g ≠ h := by
    rintro rfl
    rcases other L.feed M.feed (fun e => hij (Wire.gate.inj e)) N.feed with e|e
    · exact hpr (Wire.gate.inj e.symm)
    exact hqr (Wire.gate.inj e.symm)
  have nr : g ≠ r := by
    rintro rfl
    rcases other L.feed M.feed (fun e => hij (Wire.gate.inj e)) N.reads with e|e <;> contradiction
  exact N.before_gate hx hy eq g (lt_of_le_of_ne ht hl) nr

end Link

end QGCT.Quantum.PinCut
