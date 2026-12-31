module

public import QGCT.Masking.QueryVectorOccupancy

/-!
# The positive scalar law and a count bound uniform in the number of labels
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A : ℕ → ℕ}

def panel (k : ℕ) (v b : ℝ) :=
  Mixed.pair (Mixed.Reads (window (fun _ => k) 1 True) 2) (comparisons v b)

theorem Mode.retains (π : Mode) (hα : 0<α) (hl : α<1) (hA : Base A) (hv : 1<v)
    (hb : (2:ℝ)^α ≤ b) (hh : 2≤v*b ∨ 4≤k) : Retains π.scalar α A 1 (panel k v b) := by
  have hw := window_cap (show PolynomiallyBounded (fun _ => k) by fun_prop) 1 True
  have ht := precision_law (e:=fun n => 1/2^n) hα hl (r:=1) le_rfl hA hw
    (Eventually.of_forall fun _ => by positivity) hv hb
  rw [geometric_read] at ht
  have hm : 2≤v*b ∨ Fits A (penalty (window (fun _ => k) 1 True) 1) ∧
      Fits A (rawAllowance (fun n => 1/2^n)) := by
    rcases hh with hh|hh
    · exact Or.inl hh
    refine Or.inr ⟨?_,?_⟩
    · apply (hA.poly (show PolynomiallyBounded (fun _ => 0) by fun_prop)).weaken
      exact Eventually.of_forall fun n => by
        simp [penalty,window_status (by decide : 0<1),hh]
    apply (hA.poly (show PolynomiallyBounded (fun _ => 1) by fun_prop)).weaken
    exact Eventually.of_forall fun n => (min_le_left ..).trans (by simp)
  cases π with
  | gates =>
    rw [gates_scalar]
    exact ht.gates.mpr hm
  | prices => exact ht.prices.mpr hm

def RowsSmall (k : ℕ) (x ε : ℝ) (n : ℕ) :=
  0<k ∨ 8≤x ∧ ε≤1/2 ∧ ε*2^n ≤ x

theorem rows_small (hα : 0<α) (hv : 1<v) (hb : (2:ℝ)^α ≤ b) (hh : 2≤v*b ∨ 4≤k) :
    ∀ᶠ n in atTop, RowsSmall k (v^n) (1/b^n) n := by
  rcases hh with hh|hh
  · have hp := lt_of_lt_of_le (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hα) hb
    have hb' := lt_trans zero_lt_one hp
    filter_upwards [Dense.growth (show PolynomiallyBounded (fun _ => 8) by fun_prop) zero_lt_one hv,
      Dense.growth (show PolynomiallyBounded (fun _ => 2) by fun_prop) zero_lt_one hp] with n hu ht
    norm_num at hu ht
    refine Or.inr ⟨hu,one_div_le_one_div_of_le (by norm_num) ht,?_⟩
    rw [one_div,inv_mul_le_iff₀ (by positivity),mul_comm,← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) hh _
  exact Eventually.of_forall fun _ => Or.inl (by omega)

theorem Comparison.count (h : Comparison k x ε y δ F G) (hc : RowsSmall k x ε n) :
    (coordinates F).ncard ≤ (coordinates G).ncard * 2 := by
  apply (output_count F G).trans
  have hh : #(uncovered F G) ≤ 1 := by
    rcases hc with hh|⟨hx,he,hv⟩
    · rw [h.synchronous.rows hh];simp
    exact h.missing hx he hv
  exact Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_right (by decide : 0<2) hh)

theorem Comparison.panel (h : Comparison k (v^n) (1/b^n) y δ F G) (i : Fin j) :
    Parallel.panel k v b n (wire F i) (wire G i) :=
  ⟨(precise_iff ..).mpr (h.synchronous.wire i),h.scalar i⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
