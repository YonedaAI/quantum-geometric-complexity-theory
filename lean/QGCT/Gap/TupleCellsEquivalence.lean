module

public import QGCT.Gap.TupleCellsWindow

/-!
# An exact structural form of the scalar distortion problem

For any fixed p, it suffices to bound ordinary gates per
output polynomially on transitive balanced partitions whose
price per output lies between 1 and 1+n⁻ᵖ. In the reverse
direction a failed scalar bound produces such partitions at
arbitrarily large data arities with arbitrarily high
polynomial ordinary cost per output.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


variable {j : ℕ}


open Filter
variable {p e : ℕ}

theorem multiplier_le (e p : ℕ) (hn : 4*24^4 ≤ n) :
    n^e * (4*threshold (n^p)) ≤ n^(e+p*4+1) := by
  rw [threshold,mul_pow 24,← pow_mul,pow_succ n (e+p*4),pow_add n e]
  exact (show n^e*(4*(24^4*n^(p*4))) = n^e*n^(p*4)*(4*24^4) by ring).trans_le
    (Nat.mul_le_mul_left _ hn)

theorem pull (hf : ¬ Static f) (hx : f ∉ inputs n) (hj : 0 < j)
    (h : poolCost (cells f (depth j f+depth j f)) ≤ b*mass (depth j f)) :
    HasFactor {f} (b*(4*threshold j)) := by
  have hd := depth_large hj f
  have hu : poolCost {f} ≤ b*mass (depth j f) := by
    have hc := cost_lower hf (show 2 ≤ depth j f+depth j f by omega)
    exact (Nat.le_add_right _ _).trans (hc.trans h)
  apply hasFactor_iff_maximum.mpr
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hu
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  rw [Nat.cast_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (proportion hj hx) (Nat.cast_nonneg _))

theorem trivial (f : BooleanFunction n) (hj : 1 ≤ j) (h : Static f ∨ f ∈ inputs n) :
    HasFactor {f} j := by
  by_cases hx : f ∈ inputs n
  · apply hasFactor_iff_runs.mpr
    intro N c _
    have hh := batch_inputs (Set.singleton_subset_iff.mpr hx) 1
    rw [batchCost_one] at hh
    rw [hh,mul_zero]
    exact Nat.zero_le _
  obtain ⟨b,hb⟩ := h.resolve_right hx
  have hh : poolCost {f} ≤ 1 := by
    rw [hb]
    exact cost_from_inputs (Synthesis.const b)
  apply hasFactor_iff_maximum.mpr
  have hu : (1:ℝ) ≤ j := by exact_mod_cast hj
  apply le_trans _ (one_le_mul_of_one_le_of_one_le hu (price_base hx))
  exact_mod_cast hh

theorem converse (h : Small p) : PolynomialDistortion := by
  obtain ⟨e,he⟩ := h
  have hh : ∀ᶠ n in atTop, ∀ f : BooleanFunction n,
      HasFactor {f} (n^(e+p*4+1)) := by
    filter_upwards [he,depth_bound p,eventually_ge_atTop (4*24^4),eventually_gt_atTop 0]
      with n h₁ h₂ hn hp
    intro f
    by_cases ht : Static f ∨ f ∈ inputs n
    · exact trivial _ (Nat.pow_pos hp) ht
    push Not at ht
    have hj : 0 < n^p := by positivity
    have hd := depth_large hj f
    have hu := h₂ f
    obtain ⟨hV,hb⟩ := choice hj f
    have hc := h₁ (depth (n^p) f+depth (n^p) f) (by omega) (by omega) _ hV hb
    rw [← mass_eq] at hc
    exact (pull ht.1 ht.2 hj hc).mono (multiplier_le _ _ hn)
  exact polynomial_iff_eventual.mpr ⟨_,eventually_atTop.mp hh⟩

theorem equivalence (p : ℕ) : PolynomialDistortion ↔ Small p :=
  ⟨fun h => forward h _,converse⟩

theorem large_iff (p : ℕ) :
    ¬ PolynomialDistortion ↔
      ∀ e m, ∃ n ≥ m, ∃ k, 2 ≤ k ∧ k ≤ 2*n ∧ ∃ V : Table (n+k) k,
        Regular V ∧ Near V (n^p) ∧ n^e*2^k < poolCost (Set.range V) := by
  rw [equivalence p,Small]
  simp only [eventually_atTop]
  push Not
  rfl

end Cells

end QGCT.Gap.Tuple