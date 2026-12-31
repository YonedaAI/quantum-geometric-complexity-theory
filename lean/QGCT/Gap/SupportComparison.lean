module

public import QGCT.Gap.SupportTrim

/-!
# A constant-factor transfer principle for unrestricted complexity

The comparison is uniform over every number of copies. In addition
to comparison in both directions, the additive one-copy decoding
cost is controlled by the source price. This reduces the loss when
pulling a distortion bound back along the comparison.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Support

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Lift Filter

variable {n m a c d : ℕ} {S : Pool n} {T : Pool m}

structure Comparison (S : Pool n) (T : Pool m) (a c : ℕ) : Prop where
  upper : ∀ N, batchCost T N ≤ a*batchCost S N
  lower : ∀ N, batchCost S N ≤ 11*batchCost T N
  decode : ∀ N, N*poolCost S ≤ N*poolCost T + c*batchCost S N

theorem Comparison.of_additive {l : ℕ} (hu : ∀ N, batchCost T N ≤ a*batchCost S N)
    (hl : ∀ N, batchCost S N ≤ batchCost T N + N*l)
    (hs : ∀ N, N*l ≤ c*batchCost S N) (ht : ∀ N, N*l ≤ 10*batchCost T N) :
    Comparison S T a c := by
  refine ⟨hu,fun N => ?_,fun N => ?_⟩
  · have := hl N
    have := ht N
    omega
  have hh := hl 1
  rw [batchCost_one,batchCost_one,one_mul] at hh
  have hw := Nat.mul_le_mul_left N hh
  rw [mul_add] at hw
  exact hw.trans (Nat.add_le_add_left (hs N) _)

theorem Comparison.ordinary (h : Comparison S T a c) :
    poolCost T ≤ a*poolCost S ∧ poolCost S ≤ 11*poolCost T := by
  simpa only [batchCost_one] using And.intro (h.upper 1) (h.lower 1)

theorem scaled_limit (h : ∀ N, batchCost S N ≤ a*batchCost T N) :
    maximumPrice S ≤ a*maximumPrice T := by
  apply le_of_tendsto_of_tendsto (average_tendsto_price S)
    (tendsto_const_nhds.mul (average_tendsto_price T))
  apply Eventually.of_forall
  intro N
  change (batchCost S N:ℝ)/N ≤ (a:ℝ)*((batchCost T N:ℝ)/N)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h N) (Nat.cast_nonneg _)

theorem Comparison.prices (h : Comparison S T a c) :
    maximumPrice T ≤ a*maximumPrice S ∧ maximumPrice S ≤ 11*maximumPrice T :=
  ⟨scaled_limit h.upper,by simpa using scaled_limit h.lower⟩

theorem Comparison.factor (h : Comparison S T a c) (hd : HasFactor T d) :
    HasFactor S (a*d+c) := by
  rw [hasFactor_iff_runs]
  intro N e he
  have hu := h.upper N
  have hv := hd.bound N
  apply le_trans _ (Nat.mul_le_mul_left _ (batchCost_le he))
  linarith only [Nat.mul_le_mul_left d hu,hv,h.decode N]

theorem free_factor (hs : S ⊆ inputs n) (d : ℕ) : HasFactor S d := by
  have hc : poolCost S = 0 := Nat.eq_zero_of_le_zero ((cost_mono hs).trans (cost_free _).le)
  exact ⟨1,Nat.one_pos,unitPrice n,by simp [hc]⟩

theorem essential_batch {f : BooleanFunction n} (hf : FourCube.UsesEveryBit f)
    (h : f ∈ S) (N : ℕ) : N*(n-1) ≤ batchCost S N :=
  ((Nat.le_add_right _ _).trans (essential_lower hf N)).trans
    (batch_mono (Set.singleton_subset_iff.mpr h) N)

end QGCT.Gap.Slices.Support
