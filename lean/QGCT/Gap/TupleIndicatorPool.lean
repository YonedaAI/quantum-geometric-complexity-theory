module

public import QGCT.Gap.TupleIndicatorCut

/-!
# Placing arbitrary old pools into the selector family

Only varying functions need selectors. Both constants are
obtained by fixing the extra common bit. In particular, no
nonemptiness or positivity assumption on the original pool
or input arity is required.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Indicator

open PairTests.Isolation
open Slices.Lift (Post)

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}


def varying (S : Pool n) : Pool n := {g | g ∈ S ∧ ¬ Static g}

def cells (S : Pool n) := Fintype.card (varying S)

def column (S : Pool n) (j : Fin (cells S)) := ((Fintype.equivFin (varying S)).symm j).val

theorem column_exists (h : f ∈ varying S) : ∃ i, column S i = f :=
  ⟨Fintype.equivFin _ ⟨f,h⟩,by simp [column]⟩

theorem column_mem (S : Pool n) (j : Fin (cells S)) : column S j ∈ varying S :=
  ((Fintype.equivFin (varying S)).symm j).property

theorem columns_vary (S : Pool n) (j : Fin (cells S)) : ¬Static (column S j) :=
  (column_mem _ _).2

theorem columns_in (S : Pool n) : Set.range (column S) ⊆ S := by
  rintro _ ⟨i,rfl⟩
  exact (column_mem _ _).1

def read (S : Pool n) := mux (column S)

def lost (S : Pool n) := shortage S (read S) (2*cells S)

def width (S : Pool n) := n+(cells S+1)+7*(3*lost S)

def result (S : Pool n) : BooleanFunction (width S) :=
  compensate S (read S) (2*cells S)

theorem witness (S : Pool n) : Extension S (read S) (2*cells S) :=
  extension (nonconstant _) (price (columns_in S)) (batch (columns_in S))

theorem cost (S : Pool n) :
    gates (result S) = poolCost S + 2*cells S + 32*lost S := (witness S).cost

theorem saves (S : Pool n) (N : ℕ) :
    batchCost {result S} N + N*poolCost S + lost S*(3*(N/2)-N) ≤
      N*gates (result S) + batchCost S N := (witness S).batch N

theorem gap (S : Pool n) :
    (poolCost S:ℝ) - maximumPrice S + (lost S:ℝ)/2 ≤
      gates (result S) - maximumPrice {result S} := (witness S).price

theorem bounded (S : Pool n) : lost S ≤ poolCost S + cells S := by
  have h : cells S ≤ gates (read S) := selectors (columns_vary S)
  unfold lost shortage
  omega

theorem coface (hf : f ∈ S) : ∃ w : BitString (cells S+1), read S ∘ pin n w = f := by
  by_cases hs : Static f
  · obtain ⟨b,rfl⟩ := hs
    cases b with
    | false => exact ⟨blank _,funext (inactive _)⟩
    | true => exact ⟨mark 0,funext (active _)⟩
  obtain ⟨i,rfl⟩ := column_exists (S:=S) (f:=f) ⟨hf,hs⟩
  exact ⟨mark i.succ,cofactor _ i⟩

theorem restrict (hf : f ∈ S) :
    ∃ w : BitString (cells S+1), ∀ x : BitString n,
      result S (Xor.includeOld _ _ (Fin.append x w)) = f x := by
  obtain ⟨w,hw⟩ := coface hf
  exact ⟨w,fun x => ((witness S).restrict _).trans (congrFun hw x)⟩

end Indicator

end QGCT.Gap.Tuple
