module

public import QGCT.Batch.Characterization

/-!
# Exact one-pool gate constructions with free inputs

These rules build explicit sequential runs. The ambient projections are
kept throughout, including across free two-pool exchanges.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n a b : ℕ} {f g : BooleanFunction n} {S T U : Pool n}

def joinBit (f g : BooleanFunction n) : BooleanFunction n := fun x => f x || g x
def meetBit (f g : BooleanFunction n) : BooleanFunction n := fun x => f x && g x

def ready (S : Pool n) : Pool n := S ∪ inputs n

def Build (S T : Pool n) (a : ℕ) := Run (rules n) {ready S} {ready T} a

theorem build_or (hf : f ∈ ready S) (hg : g ∈ ready S) :
    Build S (insert (joinBit f g) S) 1 := by
  let v := fun i : Fin 2 => if i.val = 0 then f else g
  have hv (i) : v i ∈ ready S := by unfold v; split <;> assumption
  unfold Build
  simp only [ready, Set.insert_union]
  exact gate_run (ready S) .or v hv

theorem build_and (hf : f ∈ ready S) (hg : g ∈ ready S) :
    Build S (insert (meetBit f g) S) 1 := by
  let v := fun i : Fin 2 => if i.val = 0 then f else g
  have hv (i) : v i ∈ ready S := by unfold v; split <;> assumption
  unfold Build
  simp only [ready, Set.insert_union]
  exact gate_run (ready S) .and v hv

theorem Build.thenBuild (h : Build S T a) (k : Build T U b) : Build S U (a+b) :=
  Run.trans h k

theorem Build.keep (h : Build S T a) (hu : U ⊆ T) : Build S U a :=
  Run.trans h (discard_run (Set.union_subset_union hu Set.Subset.rfl))

theorem Build.from_empty (h : Build (∅ : Pool n) T a) : Run (rules n) {∅} {ready T} a := by
  have hi : ready (∅ : Pool n) = inputs n := by simp [ready]
  unfold Build at h
  rw [hi] at h
  simpa only [zero_add] using (seed_run n).trans h

theorem Build.bound (h : Build (∅ : Pool n) T a) : poolCost T ≤ a := by
  have u : Run (rules n) {∅} {T} a :=
    h.from_empty.trans (discard_run Set.subset_union_left)
  rw [← batchCost_one]
  exact batchCost_le (produces_iff.mpr (by simpa using u))

theorem ready_union (S T : Pool n) : ready S ∪ ready T = ready (S ∪ T) := by
  ext x
  simp only [ready, Set.mem_union]
  tauto

theorem ready_inter (S T : Pool n) : ready S ∩ ready T = ready (S ∩ T) := by
  ext x
  simp only [ready, Set.mem_union, Set.mem_inter_iff]
  tauto

/-- Build two overlapping pools, exchange them once, then finish the
smaller one. The counts record actual gates in the execution. -/
theorem pair_exchange {c : ℕ} (h : Build ∅ S a) (k : Build ∅ T b)
    (hu : S ∪ T = U) (hr : Build (S ∩ T) U c) :
    Run (rules n) (2 • {∅}) (2 • {ready U}) (a+b+c) := by
  have he := exchange_run (ready S) (ready T)
  rw [ready_union, ready_inter, hu] at he
  have hm := (h.from_empty.add k.from_empty).trans he
  rw [Nat.add_zero] at hm
  rw [two_nsmul, two_nsmul]
  exact hm.trans (Run.left hr _)

theorem finish_pair {c : ℕ}
    (u : Run (rules n) (2 • {∅}) (2 • {ready S}) c) (h : Build S T a) :
    batchCost T 2 ≤ c+2*a := by
  have he : Run (rules n) {ready S} {T} a :=
    Run.trans h (discard_run Set.subset_union_left)
  exact batchCost_le (produces_iff.mpr (u.trans (he.smul 2)))

theorem two_pool_price (T : Pool n) :
    2 * Batch.maximumPrice T ≤ (batchCost T 2 : ℝ) := by
  obtain ⟨_, h⟩ := bounded_overhead T
  simpa using (h 2).1

end QGCT.Gap
