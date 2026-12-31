module

public import QGCT.Gap.TupleIndicator

/-!
# Every selected cofactor pays for the entire address

After the selectors are fixed, every original wire is retained
on all data rows. Each selector and the fresh common bit is an
essential pinned variable, even when the other selected signals
share all of their old inputs.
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


open Slices

theorem batch (hs : Set.range v ⊆ S) (N : ℕ) :
    batchCost {mux v} N ≤ batchCost S N + N*(2*k) := by
  have hp := post_batch (post_part v univ) N
  rw [card_univ,Fintype.card_fin] at hp
  apply hp.trans
  apply Nat.add_le_add_right
  apply (batch_relative Set.Subset.rfl N).trans
  apply (Voting.batch_substitution (fun x : BitString (n+(k+1)) => x ∘ Fin.castAdd (k+1)) _ _).trans
  rw [batch_inputs (projections (Fin.castAdd (k+1))),zero_add]
  exact Lift.batch_mono hs _

theorem price (hs : Set.range v ⊆ S) :
    maximumPrice {mux v} ≤ maximumPrice S + (2*k:ℕ) := by
  have hp := post_price (post_part v univ)
  rw [card_univ,Fintype.card_fin] at hp
  apply hp.trans
  apply add_le_add_left
  apply (relative Set.Subset.rfl).trans
  apply (Voting.maximum_substitution (fun x : BitString (n+(k+1)) => x ∘ Fin.castAdd (k+1)) _).trans
  have hu := Voting.maximum_cost
    (Voting.coordinates (fun x : BitString (n+(k+1)) => x ∘ Fin.castAdd (k+1)))
  rw [← batchCost_one,batch_inputs (projections (Fin.castAdd (k+1))),Nat.cast_zero] at hu
  exact (add_le_of_nonpos_left hu).trans (relative (hs.trans Set.subset_union_right))

theorem pin_simple (n : ℕ) (w : BitString (k+1)) : Cut.Simple (pin n w) := by
  intro i hi
  cases i using Fin.addCases with
  | left j => exact ⟨j,fun x => Fin.append_left _ _ _⟩
  | right j => exact (hi ⟨w j,funext fun x => Fin.append_right _ _ _⟩).elim

theorem raise (x : BitString n) (j : Fin (k+1)) :
    Function.update (pin n (blank k) x) (Fin.natAdd n j)
      (!(pin n (blank k) x (Fin.natAdd n j))) = pin n (mark j) x := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    rw [Function.update_of_ne (by
      intro h
      have he := congrArg Fin.val h
      change i.val = n+j.val at he
      omega : i.castAdd (k+1) ≠ Fin.natAdd n j)]
    simp [pin]
  | right i =>
    by_cases h : i = j
    · subst i
      simp [pin,blank,mark]
    rw [Function.update_of_ne (by
      intro he
      have he' := congrArg Fin.val he
      change n+i.val = n+j.val at he'
      omega : Fin.natAdd n i ≠ Fin.natAdd n j)]
    simp [pin,blank,mark,h]

theorem uses (hv : ∀ i, ¬ Static (v i)) (j : Fin (k+1)) :
    Support.Uses (mux v) (Fin.natAdd n j) := by
  cases j using Fin.cases with
  | zero =>
    refine ⟨pin n (blank k) (fun _ => false),?_⟩
    rw [raise,active,inactive]
    decide
  | succ i =>
    obtain ⟨x,hx⟩ := nonstatic_values (hv i) true
    refine ⟨pin n (blank k) x,?_⟩
    rw [raise,inactive,← Function.comp_apply (f:=mux v),cofactor,hx]
    decide


end Indicator

end QGCT.Gap.Tuple
