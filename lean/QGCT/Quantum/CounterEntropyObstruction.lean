module

public import QGCT.Quantum.CounterEntropyStrong

/-!
# A linear-size counter meets the entropy and nonlinear variation demands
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

/-- The same 9N+5 gates handle all labelings and cyclic modes. Every mixture
with at most one changed pair split by the cut is classified correctly.
Even after erasing gates of joint entropy ≤floor(N/4000), there remain
genuine gates of sensitivity >floor(N/4000) carrying more than that many
joint Shannon bits. Two simultaneously split pairs can already defeat the
circuit through cancellation. -/
theorem obstruction (hm : 100 ≤ m) :
    ∃ C : Circuit signature (m*m) 1, C.size = 9*(m*m)+5 ∧
      ∀ G : Grid m, Tested C G ∧ Resistant C G ∧ Strong C G ∧
        ∃ i j : Labels m, i ≠ j ∧
          let w := mix (firstCut G.labeling) (G.test.row (point i)) (G.test.row (point j))
          answer C w = false ∧ directedHamiltonian m w = true := by
  refine ⟨exampleDAG m,count_size _ _,fun G =>
    ⟨tested G,?_,strong G hm,misses G (by omega)⟩⟩
  intro Advice Symbol _ _ h θ z hd he hh
  exact Counter.quadratic G (by omega) hd he hh


end QGCT.Quantum.CounterEntropy
