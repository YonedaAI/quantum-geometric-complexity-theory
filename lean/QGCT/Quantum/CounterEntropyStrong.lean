module

public import QGCT.Quantum.CounterEntropySupply

/-!
# Quadratic genuine variation survives any erasure of small joint entropy
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.CounterEntropy

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity
open QGCT.Quantum.Nonlinear

variable {n m k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable [NeZero m]
open QGCT.Quantum.Counter

omit [NeZero m] in
/-- Simultaneous entropy, count and total change demands on genuinely
nonlinear gates after arbitrary low-entropy erasures. -/
def Strong (C : Circuit signature (m*m) 1) (G : Grid m) :=
  ∀ H : Finset (Fin C.size), shannon (vector G.test C H) ≤ scale m →
    (scale m : ℝ) < shannon (vector G.test C (Nonlinear.high G.test C (scale m) \ H)) ∧
    scale m < (Nonlinear.high G.test C (scale m) \ H).card ∧
    (scale m+1)*(scale m*volume (Labels m)) ≤ charge G.test C H

theorem strong (G : Grid m) (hm : 100 ≤ m) : Strong (exampleDAG m) G := by
  obtain ⟨A,B,hp,ha,hb⟩ := supply G hm
  have p : Pulse.Paired G.test := Pulse.paired_data G.labeling G.cyclic
  have hr : Function.Injective G.test.right := second_inj G.labeling G.σ
  intro H hh
  have he := (entropy_iff _ _).mpr hh
  have hc := residual_card p hr hp ha (target m) H he
  have hg : scale m < (Nonlinear.high G.test (exampleDAG m) (scale m) \ H).card := by
    change B.card ≤ scale m + (Nonlinear.high G.test (exampleDAG m) (scale m) \ H).card at hc
    omega
  refine ⟨lt_of_not_ge ?_,hg,(Nat.mul_le_mul_right _ hg).trans (high_charge _ _ _ _)⟩
  intro e
  have hs := residual p hr hp ha (target m) H he.price ((entropy_iff _ _).mpr e).price
  omega


end QGCT.Quantum.CounterEntropy
