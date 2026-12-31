module

public import QGCT.Gap.TupleProbeJoin

/-!
# The exact exchange cost under the local charge

At all batch sizes the charged optimum of the single output
is precisely the uncharged optimum of the simultaneous table
plus two gates per addressed signal per copy. No charge for
forgetting, input acquisition or compare-exchange is needed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Probe

open PairTests.Isolation (Static)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}
  {U V W : Pool (n+(k+1))} {x y z : BooleanFunction (n+(k+1))}
  {i j : Fin (k+1)} {c t : ℕ}


open Indicator (part)

theorem merge (hv : ∀ i, ¬ Static (v i)) (j : Fin k) (I : Finset (Fin k))
    (h : up k (Set.range v) ⊆ U) (hi : part v I ∈ U) (hj : leaf v j ∈ U) :
    Run (meters n k) {U} {insert (part v (insert j I)) U} 1 := by
  let w := fun i : Fin 2 => if i.val = 0 then part v I else leaf v j
  have hw (i) : w i ∈ U := by unfold w; split <;> assumption
  apply issue_one (o:=.or) (w:=w) hw _ (joins hv h hi hj)
  funext x
  change (part v I x || leaf v j x) = _
  apply Bool.eq_iff_iff.mpr
  simp [part,leaf,lift,data]
  exact ((or_congr Iff.rfl or_comm).trans or_assoc.symm).symm

theorem build (hv : ∀ i, ¬ Static (v i)) (I : Finset (Fin k)) :
    Run (meters n k) {up k (Set.range v)} {insert (part v I) (up k (Set.range v))} (2*I.card) := by
  induction I using Finset.induction_on with
  | empty =>
    have he : part v ∅ = fun x => x (Fin.natAdd n 0) := by funext x; simp [part]
    have hm : part v ∅ ∈ up k (Set.range v) := Or.inl ⟨_,he.symm⟩
    rw [Set.insert_eq_of_mem hm,card_empty,mul_zero]
    exact .refl _
  | @insert j I hj ih =>
    let U := up k (Set.range v)
    let V := insert (part v I) U
    let W := insert (leaf v j) V
    have huv : U ⊆ V := Set.subset_insert _ _
    have hvw : V ⊆ W := Set.subset_insert _ _
    have hu := leaf_cost hv j huv
    have hw := merge hv j I (huv.trans hvw) (hvw (Set.mem_insert _ _)) (Set.mem_insert _ _)
    have hz : insert (part v (insert j I)) U ⊆ insert (part v (insert j I)) W :=
      Set.insert_subset_insert (huv.trans hvw)
    rw [card_insert_of_notMem hj,show 2*(I.card+1) = 2*I.card + 1 + 1 + 0 by omega]
    exact ((ih.trans hu).trans hw).trans (forget hz)

theorem finish (hv : ∀ i, ¬ Static (v i)) :
    Run (meters n k) {up k (Set.range v)} {{mux v}} (2*k) := by
  have h := build hv univ
  rw [card_univ,Fintype.card_fin] at h
  exact h.trans (forget (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))

theorem optimal (hv : ∀ i, ¬ Static (v i)) (N : ℕ) :
    IsLeast {c | Run (meters n k) (N • {∅}) (N • {{mux v}}) c}
      (batchCost (Set.range v) N + N*(2*k)) :=
  ⟨(up_batch k _ N).trans ((finish hv).smul N),fun _ h => lower hv h⟩

theorem optimal_single (hv : ∀ i, ¬ Static (v i)) :
    IsLeast {c | Run (meters n k) {∅} {{mux v}} c}
      (poolCost (Set.range v) + 2*k) := by
  simpa only [one_nsmul,batchCost_one,one_mul] using optimal hv 1

theorem obstruction (hv : ∀ i, ¬ Static (v i)) {g : ℕ}
    {p : Program signature (n+(k+1)) g} (hp : mux v ∈ available interpretation p)
    (hc : g < poolCost (Set.range v) + 2*k) :
    0 < debit p := by
  have hh := program_lower hv hp
  omega

end Probe

end QGCT.Gap.Tuple
