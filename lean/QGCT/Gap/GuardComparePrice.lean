module

public import QGCT.Gap.GuardReplace

/-!
# Savings survive comparison and output replacement

The two extra gates for comparison affect the ordinary
and simultaneous upper bounds equally. The chain then
adds at least one half of a unit of gap per term.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

open QGCT.Gap.PairTests.Isolation.Xor (Moves)

variable {p : Program signature (r+1) k} {a : BitString r} {w : Wire (r+1)}


def compareInputs (g : Wire r) (i : Fin 2) : Wire (r+1) :=
  if i.val = 0 then address r else g ∘ Fin.tail

def before (g : Wire r) (U : Pool r) : Pool (r+1) :=
  insert (address r) (copies (insert g U))

theorem compareParents (g : Wire r) (U : Pool r) (i : Fin 2) :
    compareInputs g i ∈ before g U := by
  unfold compareInputs
  split
  · exact Set.mem_insert _ _
  exact Set.mem_insert_of_mem _ ⟨g,Set.mem_insert _ _,rfl⟩

theorem compareSub (g : Wire r) (U : Pool r) :
    insert (low g) (sides g U) ⊆ insert (low g) (insert (high g) (before g U)) := by
  refine Set.insert_subset (Set.mem_insert _ _) ?_
  apply Set.Subset.trans _ (Set.subset_insert _ _)
  refine Set.insert_subset (Set.mem_insert _ _) ?_
  rintro _ ⟨w,hw,rfl⟩
  exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨w,Set.mem_insert_of_mem _ hw,rfl⟩)

theorem compare_batch (g : Wire r) (U : Pool r) (N : ℕ) :
    batchCost (insert (low g) (sides g U)) N ≤ batchCost (insert g U) N + N*2 := by
  have hh := gate_run (before g U) .or _ (compareParents g U)
  have hl := gate_run (insert (high g) (before g U)) .and (compareInputs g)
    (fun i => Set.mem_insert_of_mem _ (compareParents g U i))
  have hr := (hh.trans hl).trans (discard_run (compareSub g U))
  have he := batchCost_le (produces_iff.mpr ((produces_iff.mp
    (batchCost_spec (before g U) N)).trans (hr.smul N)))
  exact he.trans (Nat.add_le_add_right (copy_batch (insert g U) N) _)

theorem compare_price (g : Wire r) (U : Pool r) :
    maximumPrice (insert (low g) (sides g U)) ≤ maximumPrice (insert g U) + 2 := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained (insert (low g) (sides g U))
  have hh : p.value (insert (high g) (before g U)) ≤ p.value (before g U) + b :=
    p.step _ .or _ (compareParents g U)
  have hl : p.value (insert (low g) (sides g U)) ≤ p.value (insert (high g) (before g U)) + b :=
    (p.mono (compareSub g U)).trans (p.step _ .and (compareInputs g)
      (fun i => Set.mem_insert_of_mem _ (compareParents g U i)))
  have hu : (p.value (insert (low g) (sides g U)):ℝ)/b ≤
      (p.value (before g U):ℝ)/b + 2 := by
    rw [show (2:ℝ) = b/b + b/b by rw [div_self (show (b:ℝ) ≠ 0 by positivity)]; norm_num,
      ← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show
      p.value (insert (low g) (sides g U)) ≤ p.value (before g U) + (b+b) by omega)) (by positivity)
  rw [← hp]
  exact hu.trans (add_le_add_left ((price_le_maximum p hb _).trans (copy_price _)) _)

theorem replace_batch (g : Wire r) (U : Pool r) (m N : ℕ) :
    batchCost (replace g U m) N + m*(N/2) ≤ batchCost (insert g U) N + N*tolls m := by
  apply (attach_batch (low g) (sides g U) m N).trans
  rw [tolls,Nat.mul_add,← add_assoc]
  exact Nat.add_le_add_right (compare_batch g U N) _

theorem replace_price (g : Wire r) (U : Pool r) (m : ℕ) :
    maximumPrice (replace g U m) + m/2 ≤ maximumPrice (insert g U) + tolls m := by
  have hh := attach_price (low g) (sides g U) m
  unfold replace tolls
  push_cast
  linarith only [hh,compare_price g U]

theorem replace_gap (hg : ¬Static g) (U : Pool r) (m : ℕ) :
    (poolCost (insert g U) : ℝ) - maximumPrice (insert g U) + m/2 ≤
      (poolCost (replace g U m) : ℝ) - maximumPrice (replace g U m) := by
  rw [replace_exact hg,Nat.cast_add]
  linarith only [replace_price g U m]

theorem SortChecks.savings (hg : ¬Static g) {q : Program signature (r+1+7*m) k}
    (hq : SortChecks g U m q) (N : ℕ) :
    batchCost (replace g U m) N + N*poolCost (insert g U) + m*(N/2) ≤
      N*k + batchCost (insert g U) N := by
  have h := Nat.mul_le_mul_left N (hq.optimal hg)
  rw [replace_exact hg,Nat.mul_add] at h
  have := replace_batch g U m N
  omega

end QGCT.Gap.PairTests.Isolation.Guard
