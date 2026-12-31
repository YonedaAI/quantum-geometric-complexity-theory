module

public import QGCT.Gap.TupleCrossingFinish

/-!
# The explicit two-copy cost before rounding the group counts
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


namespace Crossing

open Edges (Pair Scheme arity tag part)

variable {g G H : ℕ}

variable {u v : BitString (arity g d)} {i j : Fin G} {s b c : Bool}

variable {P : Plan g G}


def premium (g G H d : ℕ) := 2*bankFee g G d + tailFee g G H d

theorem two (P : Plan g G) (Q : Tail G H) (d : ℕ) :
    batchCost (library (arity g d)) 2 ≤ 2*2^(arity g d) + premium g G H d := by
  have hh := exchange_bound (X:=labels (initial P d)) Set.subset_union_right
    Set.subset_union_right (direct P d)
  rw [split] at hh
  have hl := joint_cost P false d
  have hr := joint_cost P true d
  have hm := remaining P Q d
  have hi : (labels (initial P d)ᶜ).ncard ≤ (initial P d)ᶜ.ncard := Set.ncard_image_le
  have := total (initial P d)
  unfold joint at hl hr
  unfold premium
  omega

theorem plan_exists (h : 2^g ≤ 3*G.choose 2) : Nonempty (Plan g G) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [rows,Fintype.card_prod,Edges.cardinal]
  simpa [Mode] using h

theorem tail_exists (h : 2*G.choose 2 ≤ H.choose 2) : Nonempty (Tail G H) := by
  apply Function.Embedding.nonempty_of_card_le
  rwa [Fintype.card_prod,Fintype.card_bool,Edges.cardinal,Edges.cardinal]

theorem batch (hG : 2^g ≤ 3*G.choose 2) (hH : 2*G.choose 2 ≤ H.choose 2) (d : ℕ) :
    batchCost (library (arity g d)) 2 ≤ 2*2^(arity g d) + premium g G H d := by
  obtain ⟨P⟩ := plan_exists hG
  obtain ⟨Q⟩ := tail_exists hH
  exact two P Q d

end Crossing

end Cells

end QGCT.Gap.Tuple