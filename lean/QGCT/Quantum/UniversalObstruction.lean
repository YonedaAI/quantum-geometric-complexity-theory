module

public import QGCT.Quantum.UniversalTests

/-!
# Universal site crossing and strong selector tests in one linear-size circuit
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {n m k l d s : ℕ}
    {p : Program signature n k} {q : Program signature n l}
    {r : Program signature n m}
    {X Y Z : Type}

open QGCT.Quantum.Echo

variable {C : Circuit signature n 1} {x y : BitString n}
    {A : Finset (Site C)} {a b : Site C}

open QGCT.Quantum.Counter QGCT.Quantum.CounterEntropy

/-- A single linear-size circuit has every gate on a path to the output,
has a common changing wire for every two nontrivial input differences,
and has every changed site connected under every cut. It also passes the
singleton splice test, with high actual signal entropy after erasures.
Its output still disagrees with directed Hamiltonicity on a two-pair splice. -/
theorem obstruction [NeZero m] (hm : 100 ≤ m) :
    ∃ D : Circuit signature (m*m) 1, D.size ≤ 3*(9*(m*m)+5+rate*(m*m)) ∧
      Live D ∧ Overlap D.program ∧ UniversalCrossing D ∧
      ∀ G : Grid m, Tested D G ∧ Resistant D G ∧ Strong D G ∧
        Crosses (venue D) (raw D ∘ G.test.left) (raw D ∘ G.test.right) (G.test.records D) ∧
        ∃ i j : Labels m, i ≠ j ∧
          let w := mix (firstCut G.labeling) (G.test.row (point i)) (G.test.row (point j))
          answer D w = false ∧ directedHamiltonian m w = true := by
  obtain ⟨D,e,hd,he,hl,ho,hc⟩ := live_preserve (exampleDAG m)
  have hs : (exampleDAG m).size = 9*(m*m)+5 := count_size _ _
  rw [hs] at hd
  refine ⟨D,hd,hl,ho,hc,fun G =>
    ⟨he.tested (Counter.tested G),e.resistant ?_,transfer_strong e (strong G hm),
      hc.paired G.test (Pulse.paired_data G.labeling G.cyclic),?_⟩⟩
  · intro Advice Z _ _ h θ z hz hb ht
    exact Counter.quadratic G (by omega) hz hb ht
  rw [show answer D = answer (exampleDAG m) from funext he]
  exact misses G (by omega)


end QGCT.Quantum.Universal
