module

public import QGCT.Gap.FastAssembly

/-!
# Linear unrestricted complexity of the graph labels

The lower-band decision and its active event are disjunctions over
the two computed families. A copy of the same computation with all
inputs complemented handles the reflected band.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fast

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Colors Lift Voting

variable {V : Type} {G : V → V → Prop} {M : Model G V}
  {n c : ℕ} {S : Pool n}

def existsWire (v : V → BooleanFunction n) (s : Finset V) : BooleanFunction n :=
  fun x => decide (∃ i ∈ s, v i x = true)

theorem exists_gates (v : V → BooleanFunction n) (hv : ∀ i, v i ∈ S) (s : Finset V) :
    Synthesis interpretation S {existsWire v s} (s.card+1) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : existsWire v ∅ = fun _ => false := funext fun _ => by simp [existsWire]
    rw [he,card_empty]
    exact Synthesis.const false
  | @insert i s hi ih =>
    have he : existsWire v (insert i s) = (fun x => v i x || existsWire v s x) := by
      funext x
      exact Bool.eq_iff_iff.mpr (by simp [existsWire])
    rw [he,card_insert_of_notMem hi]
    simpa only [zero_add] using (Synthesis.of_mem (hv i)).or ih

variable [Fintype V]

theorem combine (v : V → BooleanFunction n)
    (hv : Synthesis interpretation S (Set.range v) c) :
    Synthesis interpretation S {existsWire v univ} (c+(Fintype.card V+1)) := by
  have ht := exists_gates (S := S ∪ Set.range v) v (fun i => Or.inr ⟨i,rfl⟩) univ
  rw [card_univ] at ht
  exact hv.trans ht

theorem active_linear (h : Linear M) :
    Synthesis interpretation (inputs _) {M.active} (47*Fintype.card V+36) := by
  have hs : (fun x => decide (M.small x)) = existsWire (below M) univ := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [existsWire,decide_eq_true_eq,below_iff,mem_univ,true_and]
    rfl
  have he : M.event Set.univ = existsWire (contained M) univ := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [existsWire,Model.event,decide_eq_true_eq,contained_iff,mem_univ,Set.mem_univ,
      true_and]
  have hs' := combine _ (below_gates h)
  have he' := combine _ (contained_gates h)
  rw [← hs] at hs'
  rw [← he] at he'
  have hr := Model.rest_gates (id_simple (arity V V))
  exact (hs'.and (hr.or he'.not)).mono Set.Subset.rfl Set.Subset.rfl (by omega)

theorem linear_cost (h : Linear M) : poolCost {M.target} ≤ 25*(arity V V+3) := by
  have ha := active_linear h
  have hb := batch_singleton mirror M.active 1
  rw [batchCost_one,batchCost_one,batchCost_one] at hb
  have hz : poolCost (coordinates (mirror (n := arity V V))) ≤ arity V V := zeros_cost _
  have hc := hb.trans (Nat.add_le_add hz (cost_from_inputs ha))
  have hd := (pool_synthesis (inputs _) {M.active ∘ mirror}).mono Set.Subset.rfl Set.Subset.rfl hc
  have hi : Synthesis interpretation (inputs (arity V V)) {Model.control} 0 :=
    Synthesis.of_mem ⟨_,rfl⟩
  have ht := ha.or (hi.and hd.not)
  apply cost_from_inputs
  apply ht.mono Set.Subset.rfl
    (Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mpr (funext M.target_formula)))
  rw [arity_eq]
  omega

end QGCT.Gap.Slices.Fast
