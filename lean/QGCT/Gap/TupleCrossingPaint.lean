module

public import QGCT.Gap.TupleCrossingNeeded

/-!
# Realizing the second bank's reserved column with six gates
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

variable {U : Pool (arity g d)}


def matchPaint (P : Plan g G) (s b : Bool) (w : Option (BitString d)) :
    BooleanFunction (arity g d) := fun x => decide (paint P s x b = w)

theorem reserved (P : Plan g G) (d : ℕ) (b : Bool) :
    matchPaint (d:=d) P true b none = fun x => !sharedFlag P x && equal g d x := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [matchPaint,decide_eq_true_eq]
  cases b <;> by_cases h : mode P x = none <;>
    by_cases hc : col x false = col x true <;>
      simp [paint,color,clean,sharedFlag,equal,h,hc,Ne.symm]

theorem colored (P : Plan g G) (b : Bool) (w : BitString d) :
    matchPaint P true b (some w) =
      fun x => (sharedFlag P x && Edges.digit g (!b) true w x) ||
        (((!sharedFlag P x) && (!equal g d x)) && Edges.digit g b true w x) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [matchPaint,decide_eq_true_eq]
  cases b <;> by_cases h : mode P x = none <;>
    by_cases hc : col x false = col x true <;>
      simp [paint,color,clean,sharedFlag,equal,Edges.digit,← show
        ∀ a, col x a = part x a true from fun _ => rfl,h,hc,Ne.symm]

theorem paint_cost (hU : needed P s d ⊆ U) (b : Bool) (w : Option (BitString d)) :
    Synthesis interpretation U {matchPaint P s b w} 6 := by
  have hd (b) (a) := digit_in (Set.subset_union_left.trans hU) b true a
  cases s with
  | false =>
    cases w with
    | none =>
      have he : matchPaint (d:=d) P false b none = (fun _ => false) := by
        funext x
        simp [matchPaint,paint,color]
      rw [he]
      exact (Synthesis.const false).mono Set.Subset.rfl Set.Subset.rfl (by decide)
    | some a =>
      have he : matchPaint P false b (some a) = Edges.digit g b true a := by
        funext x
        apply Bool.eq_iff_iff.mpr
        rw [matchPaint,decide_eq_true_eq,Edges.digit,decide_eq_true_eq]
        simp [paint,color,col]
      rw [he]
      exact (Synthesis.of_mem (hd _ _)).mono Set.Subset.rfl Set.Subset.rfl (by decide)
  | true =>
    have hs := Synthesis.of_mem (I:=interpretation) (flag_in hU)
    have he := Synthesis.of_mem (I:=interpretation) (equal_in hU)
    cases w with
    | none =>
      rw [reserved]
      exact (hs.not.and he).mono Set.Subset.rfl Set.Subset.rfl (by decide)
    | some a =>
      rw [colored]
      exact (hs.and (Synthesis.of_mem (hd _ _))).or
        ((hs.not.and he.not).and (Synthesis.of_mem (hd _ _)))

end Crossing

end Cells

end QGCT.Gap.Tuple