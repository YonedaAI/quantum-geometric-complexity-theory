module

public import QGCT.Gap.TupleSquareFailure

/-!
# A near-optimal shared decoder indexed by edges

The first g address bits select an unordered pair of groups.
Each group has a square grid of vertices with two d-bit
coordinates. The remaining four address blocks select one
vertex in each group. A label is the AND of its two endpoint
indicators. Each vertex needs only a single AND once all
row and column indicators have been constructed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


namespace Edges

variable {g G : ℕ}


abbrev Pair (G : ℕ) := {p : Fin G × Fin G // p.1 < p.2}

abbrev Scheme (g G : ℕ) := BitString g ↪ Pair G

def groups (g : ℕ) := Nat.sqrt (2*2^g) + 2

theorem cardinal (G : ℕ) : Fintype.card (Pair G) = G.choose 2 := by
  unfold Pair
  rw [Fintype.card_subtype,Fintype.card_product_filter_lt,Fintype.card_fin]

theorem enough (g : ℕ) : 2^g ≤ (groups g).choose 2 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [Nat.two_mul_choose_two,groups,Nat.add_sub_assoc (by decide : 1 ≤ 2)]
  exact (Nat.lt_succ_sqrt (2*2^g)).le.trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem exists_scheme (g : ℕ) : Nonempty (Scheme g (groups g)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [rows,cardinal]
  exact enough g

abbrev arity (g d : ℕ) := g+((d+d)+(d+d))

def key (g d : ℕ) : Fin g → Fin (arity g d) := Fin.castAdd _

def half (d : ℕ) (b : Bool) : Fin d → Fin (d+d) :=
  if b then Fin.natAdd d else Fin.castAdd d

def index (g d : ℕ) (b c : Bool) : Fin d → Fin (arity g d) :=
  Fin.natAdd g ∘ half (d+d) b ∘ half d c

def tag (x : BitString (arity g d)) : BitString g := x ∘ key g d

def part (x : BitString (arity g d)) (b c : Bool) : BitString d := x ∘ index g d b c

theorem halve (x y : BitString (d+d)) (hh : ∀ b, x ∘ half d b = y ∘ half d b) : x = y := by
  funext i
  cases i using Fin.addCases with
  | left i => exact congrFun (hh false) i
  | right i => exact congrFun (hh true) i

theorem join {x y : BitString (arity g d)} (ht : tag x = tag y)
    (hp : ∀ b c, part x b c = part y b c) : x = y := by
  have he : x ∘ Fin.natAdd g = y ∘ Fin.natAdd g :=
    halve _ _ (fun b => halve _ _ (hp b))
  funext i
  cases i using Fin.addCases with
  | left i => exact congrFun ht i
  | right i => exact congrFun he i

end Edges

end Cells

end QGCT.Gap.Tuple