module

public import QGCT.Masking.QueryBitPadding
public import QGCT.Masking.QueryProfileCriterion

/-!
# Binary prices of one padded projector

The same rounded price is optimal among whole-bit networks and among
networks whose edge dimensions are powers of two. No asymptotic block
limit is involved. The gap between the prices is the site distance.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.TensorPricing
open scoped Classical

namespace Coherent.Binary

open Amplifier

/-- An observable whose two possible values differ by a fixed amount.
The baseline may depend on the dimensions and order. -/
def Readout (A : Meter) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∃ b : ℕ → ℕ → ℕ → ℝ, ∀ {n m : ℕ} (B t : ℕ) (D : Probe n m)
    (g : BooleanFunction n), A n m B t D g =
      if D.Below g t then b n m t else b n m t + d

variable {n m t B : ℕ} {A : Meter} {d : ℝ}

theorem Readout.gap (h : Readout A d) (D : Probe n m) (f g : BooleanFunction n) :
    |A n m B t D f - A n m B t D g| =
      if (D.Below f t ↔ D.Below g t) then 0 else d := by
  obtain ⟨hd,b,hb⟩ := h
  rw [hb,hb]
  by_cases hf : D.Below f t <;> by_cases hg : D.Below g t <;>
    simp [hf,hg,abs_of_nonneg hd]

section Network

variable {P : Type*} [PseudoMetricSpace P] (a b : P) (K : Type*) [Field K]

/-- The infimum of the prices of all finite networks with binary
alphabets, observed in the original units of length times bits. -/
def binaryPrice : Meter := fun _ _ _ t D g =>
  sInf (binaryNetworkPrices a b (padded K D g t))

theorem attained (D : Probe n m) (g : BooleanFunction n) :
    IsLeast (binaryNetworkPrices a b (padded K D g t)) (binaryPrice a b K n m B t D g) ∧
    IsLeast (wholeNetworkPrices a b (padded K D g t)) (binaryPrice a b K n m B t D g) := by
  have hb := optimal_binaryNetworkPrice a b (padded K D g t)
  rw [binaryPrice,hb.csInf_eq]
  exact ⟨hb,optimal_wholeNetworkPrice ..⟩

theorem binary_formula (D : Probe n m) (g : BooleanFunction n) :
    binaryPrice a b K n m B t D g = if D.Below g t
      then dist a b * base n m t else dist a b * base n m t + dist a b := by
  rw [binaryPrice,(optimal_binaryNetworkPrice a b (padded K D g t)).csInf_eq,exact_bits]
  split <;> simp [mul_add]

theorem binary_readout : Readout (binaryPrice a b K) (dist a b) :=
  ⟨dist_nonneg,fun n m t => dist a b * base n m t,fun _ _ _ _ => binary_formula ..⟩

end Network
end Coherent.Binary

end QGCT.Masking
