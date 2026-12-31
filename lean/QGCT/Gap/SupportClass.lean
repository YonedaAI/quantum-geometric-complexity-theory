module

public import QGCT.Gap.SupportComparison

/-!
# Constant-factor universality of every fixed two-row class

First trim the inner function to its essential coordinates. Their
number is paid for at every batch size. This absorbs the entire
linear overhead of the transfer, with constants independent of the
input length and of the particular inner truth table.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Support

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Lift FourCube

variable {n k : ℕ} {f : BooleanFunction (n+1)} {g : BooleanFunction k}

def reduced (g : BooleanFunction k) : BooleanFunction (arity {g}) := g ∘ shrink {g}

def realize (f : BooleanFunction (n+1)) (g : BooleanFunction k) :
    BooleanFunction (width n (arity {g})) := transfer f (reduced g)

theorem reduced_pool (g : BooleanFunction k) : trim {g} = {reduced g} := Set.image_singleton

theorem realized (hf : UsesEveryBit f) (g : BooleanFunction k) :
    member f _ (realize f g) :=
  ⟨transfer_essential hf (arity_pos _) _,⟨sameClass _ _⟩⟩

theorem class_upper (hg : g ∉ inputs k) (f : BooleanFunction (n+1)) (N : ℕ) :
    batchCost {realize f g} N ≤ (poolCost {f}+183)*batchCost {g} N := by
  have hs : ¬ ({g} : Pool k) ⊆ inputs k := fun h => hg (h rfl)
  have ht := trim_upper {g} N
  rw [reduced_pool] at ht
  have hn := nonfree hs N
  apply (transfer_upper f (reduced g) N).trans
  linarith only [ht,arity_batch hs N,hn,batchCost_upper {f} N,
    Nat.mul_le_mul_right (poolCost {f}) hn]

theorem class_lower (hf : UsesEveryBit f) (g : BooleanFunction k) (N : ℕ) :
    batchCost {g} N ≤ batchCost {realize f g} N + N*(10*arity {g}+16) := by
  have ht := trim_lower {g} N
  rw [reduced_pool] at ht
  unfold realize
  linarith only [ht,transfer_lower hf (reduced g) N]

theorem class_comparison (hf : UsesEveryBit f) (hg : g ∉ inputs k) :
    Comparison {g} {realize f g} (poolCost {f}+183) 36 := by
  have hs : ¬ ({g} : Pool k) ⊆ inputs k := fun h => hg (h rfl)
  refine Comparison.of_additive (class_upper hg f) (class_lower hf g) (fun N => ?_) (fun N => ?_)
  · linarith only [arity_batch hs N,nonfree hs N]
  have hu : 10*arity {g}+16 ≤ 10*(width n (arity {g})-1) := by unfold width; omega
  have hl := essential_batch (realized hf g).1 (Set.mem_singleton _) N
  exact (Nat.mul_le_mul_left N hu).trans (by linarith only [hl])

def ConstantDistortion : Prop :=
  ∃ d : ℕ, ∀ (n : ℕ) (f : BooleanFunction n), HasFactor {f} d

theorem from_class (hf : UsesEveryBit f) {d : ℕ}
    (h : ∀ (j : ℕ) (v : BooleanFunction j), member f j v → HasFactor {v} d) :
    ∀ (k : ℕ) (g : BooleanFunction k), HasFactor {g} ((poolCost {f}+183)*d+36) := by
  intro k g
  by_cases hg : g ∈ inputs k
  · exact free_factor (Set.singleton_subset_iff.mpr hg) _
  exact (class_comparison hf hg).factor (h _ _ (realized hf g))

/-- The factor here is a single absolute constant across all arities. -/
theorem constant_class (hf : UsesEveryBit f) :
    ConstantDistortion ↔
      ∃ d : ℕ, ∀ (j : ℕ) (v : BooleanFunction j), member f j v → HasFactor {v} d := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,fun j v _ => h j v⟩
  rintro ⟨d,h⟩
  exact ⟨_,from_class hf h⟩

theorem constant_zero :
    ConstantDistortion ↔ ∃ d : ℕ, ∀ (j : ℕ) (v : BooleanFunction j),
      UsesEveryBit v ∧ profileCost 2 {v} = 0 → HasFactor {v} d := by
  simpa only [member,first_iff,zero_iff] using constant_class uses_first

end QGCT.Gap.Slices.Support
