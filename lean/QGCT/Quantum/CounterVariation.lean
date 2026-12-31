module

public import QGCT.Quantum.CounterCircuit

/-!
# The stress estimate survives computation of the second bit
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Counter

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {m h d s : ℕ} [NeZero m]
    {Advice Symbol : Type} [Fintype Advice] [Fintype Symbol]
    {θ : (Labels m → Bool) → Advice}
    {z : (Labels m → Bool) → Fin (counter (m*m) s).size → Symbol}

open scoped Classical

theorem quadratic (G : Grid m) (hm : 64 ≤ m)
    (hd : Describes (G.test.signals (counter (m*m) s)) θ z)
    (he : Fintype.card Advice ≤ 2^h) (hh : 88*(h+1) ≤ m*m) :
    (m*m)*(m*m*volume (Labels m)) ≤ 15488*(h+1)*∑ g, influence z g := by
  let z' (x) g := z x (preserve (m*m) s g)
  have hd' : Describes (G.test.signals (Parity.circuit (m*m))) θ z' := by
    intro x y hθ g hg
    have heq := hd x y hθ (preserve (m*m) s g) hg
    unfold Test.signals Test.signal at heq ⊢
    rwa [preserve_trace,preserve_trace] at heq
  have hs : ∑ g, influence z' g ≤ ∑ g, influence z g := by
    let U := univ.image (preserve (m*m) s)
    apply le_trans _ (sum_le_sum_of_subset (f:=influence z) (subset_univ U))
    unfold U
    rw [sum_image (preserve_inj _ _).injOn]
    exact le_rfl
  exact (Parity.quadratic G hm hd' he hh).trans (Nat.mul_le_mul_left _ hs)

end QGCT.Quantum.Counter
