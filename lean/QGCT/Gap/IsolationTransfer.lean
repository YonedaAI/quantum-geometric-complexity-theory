module

public import QGCT.Gap.IsolationCertified

/-!
# Transferring arbitrary singleton circuit lower bounds

Adjoining m disjoint seven-bit tests to a nonconstant
Boolean output by OR adds between 11m−1 and 11m gates
in the ordinary shared AND/OR/NOT model. The potential
loss of one is uniform in m and in the ground function.
A batch still saves a gate per two copies per block.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {g : Wire r}

open QGCT.Masking (shift)

theorem chain_lower (hg : ¬ Static g) (m : ℕ) :
    poolCost {g} + 11*m ≤ poolCost {chain g m} + 1 := by
  obtain ⟨b,hb⟩ := nonstatic_values hg false
  obtain ⟨k,hk,hu⟩ := Certificate.recover hg hb m
  have he : (g ∘ shift b) ∘ shift b = g := by funext s; simp [shift_cancel]
  have hh := Certificate.ordinary hk
  rw [he] at hh
  omega

theorem chain_ordinary (hg : ¬ Static g) (m : ℕ) :
    complexity interpretation (Cslib.Circuits.single g) + 11*m ≤
        complexity interpretation (Cslib.Circuits.single (chain g m)) + 1 ∧
    complexity interpretation (Cslib.Circuits.single (chain g m)) ≤
        complexity interpretation (Cslib.Circuits.single g) + 11*m := by
  rw [← optimalPrice_singleton,← optimalPrice_singleton]
  exact ⟨chain_lower hg m,(chain_size hg m).2⟩

theorem chain_rigid (hg : ¬ Static g) (he : binarySize g = poolCost {g}) (m : ℕ) :
    poolCost {chain g m} = poolCost {g} + 11*m := by
  have hh := chain_size hg m
  rw [he] at hh
  exact le_antisymm hh.2 hh.1

theorem chain_amplifies (hg : ¬ Static g) (m : ℕ) :
    maximumPrice {chain g m} + (poolCost {g}:ℝ) + (m:ℝ)/2 ≤
    (poolCost {chain g m}:ℝ) + maximumPrice {g} + 1 := by
  have hh : (poolCost {g}:ℝ) + 11*(m:ℝ) ≤ poolCost {chain g m} + (1:ℝ) := by
    exact_mod_cast chain_lower hg m
  linarith only [hh,chain_price g m]

theorem chain_saves (hg : ¬ Static g) (m N : ℕ) :
    batchCost {chain g m} N + N*poolCost {g} + m*(N/2) ≤
    N*poolCost {chain g m} + batchCost {g} N + N := by
  have hh := Nat.mul_le_mul_left N (chain_lower hg m)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at hh
  have := chain_batch g m N
  omega

theorem chain_transfer (hg : ¬ Static g) (m : ℕ) :
    ∃ f : Wire (r+7*m), ¬ Static f ∧ binarySize f = binarySize g + 11*m ∧
    poolCost {g} + 11*m ≤ poolCost {f} + 1 ∧ poolCost {f} ≤ poolCost {g} + 11*m ∧
    (∀ N, batchCost {f} N + m*(N/2) ≤ batchCost {g} N + N*(11*m)) ∧
    maximumPrice {f} ≤ maximumPrice {g} + 21*(m:ℝ)/2 :=
  ⟨chain g m,chain_nonstatic hg m,chain_exact hg m,chain_lower hg m,
    (chain_size hg m).2,chain_batch g m,chain_price g m⟩

def deficit (g : Wire r) (m : ℕ) := poolCost {g} + 11*m - poolCost {chain g m}

theorem deficit_le (hg : ¬ Static g) (m : ℕ) : deficit g m ≤ 1 :=
  Nat.sub_le_iff_le_add'.mpr (chain_lower hg m)

theorem deficit_mono (hg : ¬ Static g) : Monotone (deficit g) := by
  apply monotone_nat_of_le_succ
  intro m
  have hh := (joined_size (next (r+7*m)) (chain_nonstatic hg m)).2
  rw [← optimalPrice_singleton,← optimalPrice_singleton] at hh
  change poolCost {chain g (m+1)} ≤ poolCost {chain g m} + 11 at hh
  unfold deficit
  omega

theorem chain_alternative (hg : ¬ Static g) :
    (∀ m, poolCost {chain g m} = poolCost {g} + 11*m) ∨
    ∃ d : ℕ, 0 < d ∧ ∀ m, poolCost {chain g m} + (if d ≤ m then 1 else 0) =
      poolCost {g} + 11*m := by
  by_cases hn : ∃ m, 0 < deficit g m
  · right
    let d := Nat.find hn
    have hd : 0 < deficit g d := Nat.find_spec hn
    refine ⟨d,?_,?_⟩
    · by_contra! hz
      have he : d = 0 := by omega
      rw [he] at hd
      simp [deficit,chain] at hd
    intro m
    have hu := (chain_size hg m).2
    have hx := deficit_le hg m
    split
    · next h =>
      have hl := hd.trans_le (deficit_mono hg h)
      unfold deficit at hl hx
      omega
    · next h =>
      have hl : ¬ 0 < deficit g m := fun hm => h (Nat.find_min' hn hm)
      unfold deficit at hl
      omega
  left
  intro m
  have hu := (chain_size hg m).2
  have hl : ¬ 0 < deficit g m := fun hm => hn ⟨_,hm⟩
  unfold deficit at hl
  omega

end QGCT.Gap.PairTests.Isolation
