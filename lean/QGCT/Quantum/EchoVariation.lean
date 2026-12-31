module

public import QGCT.Quantum.EchoTail

/-!
# A logarithmic amplification even after a shared dictionary
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Token

variable {m r t h : ℕ} {C : Circuit signature (m*m) 1}

open scoped Classical


namespace Distant

variable (D : Distant C r) {Advice Symbol : Type}
    {θ : (Labels m → Bool) → Advice} {d k : ℕ}

/-- Free advice can encode arbitrary highly reused signals.
Only the changes in local residuals are counted. -/
theorem stable [Fintype Advice] [Fintype Symbol]
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (ht : t ≤ r)
    {z : (Labels m → Bool) → Site C → Symbol}
    (hd : Describes (D.test.records C) θ z) (he : Fintype.card Advice ≤ 2^h)
    (hh : 88*Venue.palette 6 t*h ≤ m*m) :
    t*(m*m)*volume (Labels m) ≤ 88*∑ v, influence z v := by
  have hl := D.load hc ht hd he
  linarith only [hl,Nat.mul_le_mul_left (t*volume (Labels m)) hh]

/-- Total paired sensitivity of the actual wire and argument records. -/
theorem total (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    r*(m*m)*volume (Labels m) ≤ 44*∑ v, influence (D.test.records C) v := by
  have hd : Describes (D.test.records C) (fun _ => ()) (D.test.records C) :=
    fun _ _ _ _ e => e
  simpa only [Nat.zero_mul,Nat.mul_zero,Nat.zero_add] using
    D.load hc (le_refl _) hd (h:=0) (by simp)

end Distant

end QGCT.Quantum.Echo
