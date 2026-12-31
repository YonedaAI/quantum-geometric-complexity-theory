module

public import QGCT.Gap.SupportClass

/-!
# Constant-factor transfer for whole pools of simultaneous outputs

The transformed pool has zero cost for every two-row invariant
price. Each of its outputs depends on every coordinate. The source
can have arbitrarily many outputs, including an exponential number.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Support

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Lift FourCube

variable {n : ℕ} {S : Pool n}

def size (S : Pool n) := arity S+(bits (arity S)+3)

def realizePool (S : Pool n) : Pool (size S) := embeddedPool (bits (arity S)) (trim S)

def HiddenEssential (T : Pool n) : Prop :=
  profileCost 2 T = 0 ∧ ∀ f ∈ T, UsesEveryBit f ∧ Monotone f ∧ SelfDual f

theorem realized_pool (S : Pool n) : HiddenEssential (realizePool S) :=
  ⟨invisible (bits_enough _) _,embedded_essential (arity_pos S) (bits_enough _) (trim S)⟩

theorem size_le (S : Pool n) : size S ≤ 2*n+11 := by
  have hl := width_le 0 (arity S)
  have hu := arity_le S
  unfold size
  unfold width at hl
  omega

theorem pool_upper (hs : ¬ S ⊆ inputs n) (N : ℕ) :
    batchCost (realizePool S) N ≤ 368*batchCost S N := by
  apply (embedded_factor (trim S) N).trans
  linarith only [trim_upper S N,arity_batch hs N,nonfree hs N]

theorem pool_lower (S : Pool n) (N : ℕ) :
    batchCost S N ≤ batchCost (realizePool S) N + N*(10*arity S+13) := by
  change batchCost S N ≤ batchCost (embeddedPool _ (trim S)) N + _
  linarith only [trim_lower S N,embedded_lower (bits_enough _) (trim S) N]

theorem pool_comparison (hs : ¬ S ⊆ inputs n) :
    Comparison S (realizePool S) 368 33 := by
  refine Comparison.of_additive (pool_upper hs) (pool_lower S) (fun N => ?_) (fun N => ?_)
  · linarith only [arity_batch hs N,nonfree hs N]
  obtain ⟨g,hg,_⟩ := Set.not_subset.mp hs
  have ht : (realizePool S).Nonempty :=
    ⟨_,⟨_,⟨g,hg,rfl⟩,rfl⟩⟩
  obtain ⟨f,hf⟩ := ht
  have hu : 10*arity S+13 ≤ 10*(size S-1) := by unfold size; omega
  have hl := essential_batch ((realized_pool S).2 f hf).1 hf N
  exact (Nat.mul_le_mul_left N hu).trans (by linarith only [hl])

theorem from_hidden {d : ℕ} (h : ∀ (j : ℕ) (T : Pool j), HiddenEssential T → HasFactor T d) :
    ∀ (n : ℕ) (S : Pool n), HasFactor S (368*d+33) := by
  intro n S
  by_cases hs : S ⊆ inputs n
  · exact free_factor hs _
  exact (pool_comparison hs).factor (h _ _ (realized_pool S))

theorem constant_pools :
    (∃ d : ℕ, ∀ (n : ℕ) (S : Pool n), HasFactor S d) ↔
      ∃ d : ℕ, ∀ (n : ℕ) (S : Pool n), HiddenEssential S → HasFactor S d := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,fun n S _ => h n S⟩
  rintro ⟨d,h⟩
  exact ⟨_,from_hidden h⟩

theorem polynomial_pools :
    (∃ d : ℕ, ∀ (n : ℕ) (S : Pool n), HasFactor S ((n+2)^d)) ↔
      ∃ d : ℕ, ∀ (n : ℕ) (S : Pool n), HiddenEssential S → HasFactor S ((n+2)^d) := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨d,fun n S _ => h n S⟩
  rintro ⟨d,h⟩
  refine ⟨4*d+9,?_⟩
  intro n S
  by_cases hs : S ⊆ inputs n
  · exact free_factor hs _
  apply ((pool_comparison hs).factor (h _ _ (realized_pool S))).mono
  have hl : size S + 2 ≤ (n+2)^4 := (Nat.add_le_add_right (size_le S) _).trans (by
    linarith only [Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (n^4)])
  have hu := Nat.pow_le_pow_left hl d
  rw [← pow_mul] at hu
  have hc : 512 ≤ (n+2)^9 := Nat.pow_le_pow_left (show 2 ≤ n+2 by omega) 9
  have hp : 1 ≤ (n+2)^(4*d) := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  have := Nat.mul_le_mul_left ((n+2)^(4*d)) hc
  omega

end QGCT.Gap.Slices.Support
