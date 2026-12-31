module

public import QGCT.Coverage.Ceiling

/-!
# Reading gate tests from a coverage valuation
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Coverage

variable {Ω : Type*} [Fintype Ω] {n : ℕ} (w : Weights Ω) (A : Ω → Pool n)

/-- A test contributes its weight if the pool includes at least one
function that this test excludes. -/
def value (s : Pool n) := w.total (fun i => ind (¬ s ⊆ A i))

theorem value_singleton (f : Fn n) :
    value w A {f} = w.total (fun i => miss (A i) f) := by
  simp only [value, miss, Set.singleton_subset_iff]

theorem value_step (s : Pool n) (f : Fn n) :
    value w A (insert f s) = value w A s + cost w A (fun i => s ⊆ A i) f := by
  unfold value cost
  rw [← w.add]
  congr 1
  funext i
  by_cases hs : s ⊆ A i <;> by_cases hf : f ∈ A i <;>
    simp [Set.insert_subset_iff, ind, hs, hf]

theorem legal_of_step {c : ℝ} (hc : 0 ≤ c)
    (hfree : value w A (inputs n) = 0)
    (hstep : ∀ (o : Op) (v : Fin (signature.Arity o) → Fn n),
      value w A (insert (applyGate o v) (Set.range v)) ≤ value w A (Set.range v) + c)
    (hpos : ∀ i, 0 < w.val i) : Legal w A c where
  nonneg := hc
  free i j := by
    by_contra hj
    have hh : ¬ (inputs n : Pool n) ⊆ A i := fun h => hj (h ⟨j, rfl⟩)
    have hp : 0 < value w A (inputs n) := by
      apply sum_pos'
      · exact fun k _ => mul_nonneg (w.nonneg _) (ind_nonneg _)
      · exact ⟨i, mem_univ _, mul_pos (hpos _) (by simp [ind, hh])⟩
    exact hp.ne' hfree
  gate o v := by
    have h := hstep o v
    rw [value_step, add_le_add_iff_left] at h
    simpa only [cost, Set.range_subset_iff] using h

/-- It suffices to bound marginal cost at the gate's exact operand pool.
This theorem permits zero weights. -/
theorem ceiling_of_step {c : ℝ} (hc : 0 ≤ c)
    (hfree : value w A (inputs n) = 0)
    (hstep : ∀ (o : Op) (v : Fin (signature.Arity o) → Fn n),
      value w A (insert (applyGate o v) (Set.range v)) ≤ value w A (Set.range v) + c)
    (f : Fn n) : value w A {f} ≤ (40 + 2816*n)*c := by
  let I := {i : Ω // 0 < w.val i}
  let B : I → Pool n := fun i => A i.val
  let w' : Weights I := ⟨fun i => w.val i.val, fun i => i.property.le⟩
  have he (s : Pool n) : value w A s = value w' B s := by
    apply Eq.symm
    unfold value Weights.total
    apply Fintype.sum_of_injective (Subtype.val : I → Ω) Subtype.val_injective
    · intro i hi
      have hn : ¬ 0 < w.val i := fun h => hi ⟨⟨i, h⟩, rfl⟩
      rw [le_antisymm (le_of_not_gt hn) (w.nonneg i), zero_mul]
    · exact fun _ => rfl
  simp_rw [he] at hfree hstep ⊢
  rw [value_singleton]
  exact (legal_of_step w' B hc hfree hstep (fun i => i.property)).ceiling f

/-- A price with this form has a universal ceiling. -/
theorem price_ceiling (p : Price n) (h : ∀ s, (p.value s : ℝ) = value w A s) (f : Fn n) :
    p.value {f} ≤ 40 + 2816*n := by
  have hf : value w A (inputs n) = 0 := by rw [← h, p.free, Nat.cast_zero]
  have hs (o : Op) (v : Fin (signature.Arity o) → Fn n) :
      value w A (insert (applyGate o v) (Set.range v)) ≤ value w A (Set.range v) + 1 := by
    rw [← h, ← h]
    exact_mod_cast p.step _ o v (fun j => Set.mem_range_self j)
  have he := ceiling_of_step w A zero_le_one hf hs f
  rw [← h, mul_one] at he
  exact_mod_cast he

end QGCT.Coverage
