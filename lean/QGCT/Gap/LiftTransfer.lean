module

public import QGCT.Gap.LiftRestriction

/-!
# Transferring actual gate complexity inside a two-row class

For any essential f on n+1 inputs and any g on k ≥ 2 inputs, the
transferred function is essential and equivalent to f by monotone
self-dual substitutions. Its genuine shared-gate batch costs follow
those of g within a linear overhead per copy and the cost of f.
The comparison is simultaneous in the batch size. Taking limits
gives the same estimates on optimal submodular prices.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open FourCube Filter

variable {n k m : ℕ} {f : BooleanFunction (n+1)}

def width (n k : ℕ) := n+(k+(bits k+3))

def transfer (f : BooleanFunction (n+1)) (g : BooleanFunction k) : BooleanFunction (width n k) :=
  graft f (embed (bits k) g)

def sameClass (f : BooleanFunction (n+1)) (g : BooleanFunction k) : Mutual f (transfer f g) :=
  equivalent f (mono (bits_enough k) g) (dual (bits_enough k) g)

theorem transfer_essential (hf : UsesEveryBit f) (hk : 2 ≤ k) (g : BooleanFunction k) :
    UsesEveryBit (transfer f g) :=
  graft_essential hf (essential hk (bits_enough k) g)
    (mono (bits_enough k) g) (dual (bits_enough k) g)

theorem transfer_injective (hf : UsesEveryBit f) :
    Function.Injective (transfer (k := k) f) := by
  intro g g' he
  obtain ⟨x,b,hx⟩ := literal hf
  funext y
  have hh := congrFun he (Fin.append x (decoder k (bits k) y))
  simp only [transfer,graft_append,hx] at hh
  rw [show embed _ g _ = g y from congrFun (decode (bits_enough k) g) y,
    show embed _ g' _ = g' y from congrFun (decode (bits_enough k) g') y] at hh
  cases b <;> simpa using hh

theorem width_le (n k : ℕ) : width n k ≤ n + 2*k + 7 := by
  have h : bits k ≤ k+4 := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le
  unfold width
  omega

theorem transfer_lower (hf : UsesEveryBit f) (g : BooleanFunction k) (N : ℕ) :
    batchCost {g} N ≤ batchCost {transfer f g} N + N*(10*k+15) := by
  have hu := decode_batch (bits_enough k) g N
  have hv := inner_lower hf (embed (bits k) g) N
  change batchCost {g} N ≤ batchCost {graft f (embed (bits k) g)} N + _
  rw [Nat.mul_add N _ 12] at hu
  rw [Nat.mul_add N _ 15]
  omega

theorem transfer_outer (f : BooleanFunction (n+1)) (g : BooleanFunction k) (N : ℕ) :
    batchCost {f} N ≤ batchCost {transfer f g} N :=
  outer_lower (mono (bits_enough k) g) (dual (bits_enough k) g) f N

theorem transfer_upper (f : BooleanFunction (n+1)) (g : BooleanFunction k) (N : ℕ) :
    batchCost {transfer f g} N ≤ batchCost {f} N + batchCost {g} N + N*(41*k+100) := by
  rw [add_assoc]
  exact (graft_upper f _ N).trans (Nat.add_le_add_left (encode_linear g N) _)

theorem shared_gate_bounds (hf : UsesEveryBit f) (g : BooleanFunction k) :
    complexity interpretation (single g) ≤
        complexity interpretation (single (transfer f g)) + (10*k+15) ∧
    complexity interpretation (single (transfer f g)) ≤
        complexity interpretation (single f) + complexity interpretation (single g) + (41*k+100) := by
  simpa only [singleton_cost_one,one_mul] using
    And.intro (transfer_lower hf g 1) (transfer_upper f g 1)

theorem limit_add {A : Pool n} {B : Pool k} {c : ℕ}
    (h : ∀ N, batchCost A N ≤ batchCost B N + N*c) :
    maximumPrice A ≤ maximumPrice B + c := by
  apply le_of_tendsto_of_tendsto (average_tendsto_price A)
    ((average_tendsto_price B).add tendsto_const_nhds)
  apply (eventually_gt_atTop (0:ℕ)).mono
  intro N hN
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hu : (batchCost A N : ℝ) ≤ batchCost B N + (N:ℝ)*c := by exact_mod_cast h N
  change (batchCost A N : ℝ)/N ≤ (batchCost B N : ℝ)/N + c
  rw [div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',mul_comm (c:ℝ)]
  exact hu

theorem limit_sum {A : Pool n} {B : Pool k} {D : Pool m} {c : ℕ}
    (h : ∀ N, batchCost A N ≤ batchCost B N + batchCost D N + N*c) :
    maximumPrice A ≤ maximumPrice B + maximumPrice D + c := by
  apply le_of_tendsto_of_tendsto (average_tendsto_price A)
    (((average_tendsto_price B).add (average_tendsto_price D)).add tendsto_const_nhds)
  apply (eventually_gt_atTop (0:ℕ)).mono
  intro N hN
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hu : (batchCost A N : ℝ) ≤ batchCost B N + batchCost D N + (N:ℝ)*c := by
    exact_mod_cast h N
  change (batchCost A N : ℝ)/N ≤ (batchCost B N : ℝ)/N + (batchCost D N : ℝ)/N + c
  rw [← add_div,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',mul_comm (c:ℝ)]
  exact hu

theorem price_lower (hf : UsesEveryBit f) (g : BooleanFunction k) :
    maximumPrice {g} ≤ maximumPrice {transfer f g} + (10*k+15:ℕ) :=
  limit_add (transfer_lower hf g)

theorem price_upper (f : BooleanFunction (n+1)) (g : BooleanFunction k) :
    maximumPrice {transfer f g} ≤ maximumPrice {f} + maximumPrice {g} + (41*k+100:ℕ) :=
  limit_sum (transfer_upper f g)


end QGCT.Gap.Slices.Lift
