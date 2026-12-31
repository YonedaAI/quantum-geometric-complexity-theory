module

public import QGCT.Gap.TupleWideEstimate
public import Cslib.Computability.Circuit.Boolean.Lupanov

/-!
# A uniform estimate over all partitions into inputs and output labels

Use CSLib's scalar Lupanov theorem when the input count dominates.
Use the shared library otherwise. The same threshold works over
all arities adding up to the prescribed width or more.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


variable {c : ℕ}

theorem scalar_limit (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : BooleanFunction n,
      c*n*complexity interpretation (single f) ≤ (c+1)*2^n := by
  obtain ⟨n₀,h⟩ := Lupanov.complexity_le (1/(c:ℝ)) (by positivity)
  refine ⟨n₀+1,fun n hn f => ?_⟩
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hc' : 0 < (c:ℝ) := Nat.cast_pos.mpr hc
  have he := (le_div_iff₀ hn').mp (h n (by omega) f)
  have h' : (c:ℝ)*n*complexity interpretation (single f) ≤ (c+1:ℝ)*2^n := by
    convert mul_le_mul_of_nonneg_left he hc'.le using 1
    · ring
    field_simp
  exact_mod_cast h'

theorem narrow_limit (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d, ∀ v : Table n d,
      c*n*poolCost (Set.range v) ≤ (c+1)*2^(n+d) := by
  obtain ⟨n₀,h⟩ := scalar_limit hc
  refine ⟨n₀,fun n hn d v => ?_⟩
  apply (Nat.mul_le_mul_left _ (Voting.range_cost v)).trans
  rw [mul_sum]
  apply (sum_le_sum (s := univ) (fun i _ => h n hn (v i))).trans
  rw [sum_const,card_univ,rows,smul_eq_mul,pow_add]
  exact (by ring : 2^d*((c+1)*2^n) = (c+1)*(2^n*2^d)).le

theorem upper (hc : 0 < c) :
    ∃ m₀ : ℕ, ∀ n d, m₀ ≤ n+d → ∀ v : Table n d,
      c*max n d*poolCost (Set.range v) ≤ (c+1)*2^(n+d) := by
  obtain ⟨n₀,h⟩ := narrow_limit hc
  obtain ⟨d₀,h'⟩ := wide_limit c
  refine ⟨2*(n₀+d₀),fun n d h₀ v => ?_⟩
  rcases le_total n d with hn|hd
  · rw [max_eq_right hn]
    exact h' d (by omega) n hn v
  rw [max_eq_left hd]
  exact h n (by omega) d v

end QGCT.Gap.Tuple
