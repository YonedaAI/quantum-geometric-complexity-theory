module

public import QGCT.Quantum.CounterCancellation

/-!
# All single-crossing answers and high gate sensitivity in one small DAG
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Counter

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Token

variable {m : ℕ} [NeZero m]

open scoped Classical

def target (m : ℕ) := mark (Fin (rows m)) (Fin (columns m))

def exampleDAG (m : ℕ) [NeZero m] := counter (m*m) (target m)

def answer {n : ℕ} (C : Circuit signature n 1) (x : BitString n) :=
  C.program.trace interpretation x (C.outputs 0)

lemma answers (x : BitString (m*m)) :
    answer (exampleDAG m) x = accepts (target m) x :=
  congrFun (correct (m*m) (target m) x) 0

omit [NeZero m] in
def Tested {m : ℕ} (C : Circuit signature (m*m) 1) (G : Grid m) :=
  (∀ x, answer C (G.test.row x) = false) ∧
  (∀ x y : Labels m → Bool, ∀ D, ∀ i : Labels m,
    (∀ j, x j ≠ y j → Token.Split G.labeling G.σ D j → j = i) →
    answer C (mix D (G.test.row x) (G.test.row y)) =
      directedHamiltonian m (mix D (G.test.row x) (G.test.row y)))

omit [NeZero m] in
def Resistant {m : ℕ} (C : Circuit signature (m*m) 1) (G : Grid m) :=
  ∀ {Advice Symbol : Type} [Fintype Advice] [Fintype Symbol] {h : ℕ}
    (θ : (Labels m → Bool) → Advice) (z : (Labels m → Bool) → Fin C.size → Symbol),
    Describes (G.test.signals C) θ z → Fintype.card Advice ≤ 2^h → 88*(h+1) ≤ m*m →
      (m*m)*(m*m*volume (Labels m)) ≤ 15488*(h+1)*∑ g, influence z g

theorem tested (G : Grid m) : Tested (exampleDAG m) G := by
  constructor
  · exact fun x => (answers _).trans (rejects G.labeling (σ:=G.σ) x)
  exact fun x y D i h => (answers _).trans (one_cross G.labeling G.cyclic D x y i h)

theorem misses (G : Grid m) (hm : 64 ≤ m) :
    ∃ i j : Labels m, i ≠ j ∧
      let w := mix (firstCut G.labeling) (G.test.row (point i)) (G.test.row (point j))
      answer (exampleDAG m) w = false ∧ directedHamiltonian m w = true := by
  have h : 1 < Fintype.card (Labels m) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    have := (sizes (m:=m) (by omega)).2.2
    have := Nat.mul_le_mul hm hm
    omega
  obtain ⟨i,j,hn⟩ := (Fintype.one_lt_card_iff_nontrivial.mp h).exists_pair_ne
  refine ⟨i,j,hn,?_⟩
  dsimp only
  rw [answers]
  exact two_cross G.labeling G.cyclic i j hn

/-- In every grid, all diagonal rejections and all mixtures separating at
most one differing pair are decided correctly. Even near-quadratic total
mean sensitivity after shared advice is compatible with linear size here.
The unrestricted crossing condition fails as soon as two pairs may split. -/
theorem obstruction (hm : 64 ≤ m) :
    ∃ C : Circuit signature (m*m) 1, C.size = 9*(m*m)+5 ∧
      ∀ G : Grid m, Tested C G ∧ Resistant C G ∧
        ∃ x, answer C x = false ∧ directedHamiltonian m x = true := by
  refine ⟨exampleDAG m,count_size _ _,fun G => ⟨tested G,?_,?_⟩⟩
  · intro Advice Symbol _ _ h θ z hd he hh
    exact quadratic G hm hd he hh
  obtain ⟨i,j,_,h⟩ := misses G hm
  exact ⟨_,h⟩

end QGCT.Quantum.Counter
