module

public import QGCT.Agreement.Bound
public import QGCT.Masking.QueryInterpolationBudget

/-!
# Matching finite list lengths up to numerical constants
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Agreement

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Masking QGCT.Masking.Rigidity QGCT.Masking.Coherent
open QGCT.Moments QGCT.Voting

variable {n m k d : ℕ} {I : Type*} [Fintype I]

variable {s r B : ℕ}

def tolerance (B : ℕ) : ℝ := ((B:ℝ)-1)/(4*B)

theorem tolerance_ok (hB : 2 ≤ B) :
    0 ≤ tolerance B ∧ tolerance B < 1/4 ∧ 4 * tolerance B * B = (B:ℝ)-1 := by
  have hp : (0:ℝ) < B := by positivity
  have h : (2:ℝ) ≤ B := by exact_mod_cast hB
  unfold tolerance
  refine ⟨div_nonneg (by linarith) (by positivity),?_,?_⟩
  · rw [div_lt_iff₀ (by positivity)]; linarith
  field_simp

theorem factor {u : ℕ} (hB : 2 ≤ B)
    (hu : (2:ℝ)^k * B^2 < 3*((2:ℝ)^k - 1 + u)) : B^2 * 2^k < 12*u := by
  have hh : (4:ℝ) ≤ (B:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hB 2
  have hr : (B:ℝ)^2*2^k < 12 * u := by
    linarith [mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^k)]
  exact_mod_cast hr

theorem constant_loss {u : ℕ} (hB : 2 ≤ B)
    (hx : (2:ℝ)^k < 3*(1-4*tolerance B)^2*((2:ℝ)^k - 1 + u)) :
    B^2 * 2^k < 12*u := by
  have hp : (0:ℝ) < B := by positivity
  have hd : (1-4*tolerance B) * B = 1 := by linarith [(tolerance_ok hB).2.2]
  have hu : (2:ℝ)^k * B^2 < 3*((2:ℝ)^k - 1 + u) := by
    have hh := mul_lt_mul_of_pos_right hx (sq_pos_of_pos hp)
    have ht : (1-4*tolerance B)^2 * B^2 = 1 := by rw [← mul_pow,hd,one_pow]
    linarith only [hh,congrArg (fun x : ℝ => 3*x*((2:ℝ)^k-1+u)) ht]
  exact factor hB hu

theorem necessary (hn : 16 ≤ n) (hr : d ≤ r * Sparse.width n)
    (hd : (B^2 * 2^k)^2 ≤ 2^d) (hs : affordable n s r d k)
    (hm : 0 < m) (hB : 2 ≤ B) (z : Fin m → BitString n) (f : BooleanFunction n)
    (hh : ∀ g, Small s g → ∀ a, Window.stable (tolerance B) m (Window.flags (labelled f z) g a)) :
    B^2 * 2^k < 12 * #(support z) := by
  by_cases ht : #(support z) < B^2 * 2^k
  · have hp : #(support z) * #(support z) < 2^d := by
      rw [← sq]
      exact (Nat.pow_lt_pow_left ht (by decide : (2:ℕ) ≠ 0)).trans_le hd
    exact constant_loss hB (robust hn hr hp hs hm (tolerance_ok hB).1 (tolerance_ok hB).2.1 hh)
  have hp : 0 < B^2 * 2^k := by positivity
  omega

theorem sufficient_length (hn : 16 ≤ n) (hs : n+1 ≤ s) (ht : s ≤ 2^k)
    (hu : k*s ≤ 16*2^k) (B : ℕ) :
    tests n B (circuitBits n s) ≤ 4112 * (B^2 * 2^k) := by
  have hh := (Interpolation.bits_scale hn hs).2
  have hl : Nat.log 2 s ≤ k :=
    (Nat.log_mono_right ht).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
  have hl' := Nat.mul_le_mul_left s hl
  rw [Nat.mul_comm s k] at hl'
  have hv : circuitBits n s + n + 1 + 1 ≤ 257 * 2^k := by
    unfold Interpolation.bits at hh
    have hp : 0 < 2^k := by positivity
    rw [mul_assoc] at hh
    omega
  unfold tests Game.samples
  exact (Nat.mul_le_mul_left _ hv).trans_eq (by ring)

theorem comparable (hn : 16 ≤ n) (hs : n+1 ≤ s) (ht : s ≤ 2^k)
    (hu : k*s ≤ 16*2^k) (hr : d ≤ r * Sparse.width n)
    (hd : (B^2 * 2^k)^2 ≤ 2^d) (ha : affordable n s r d k)
    (hB : 2 ≤ B) {f : BooleanFunction n} (hf : reconstruction n B s < Moments.size f) :
    Window.Witness (Window.stable (tolerance B)) (tests n B (circuitBits n s)) f (Small s) ∧
    ∀ m, 0 < m → Window.Witness (Window.stable (tolerance B)) m f (Small s) →
      tests n B (circuitBits n s) < 49344*m := by
  refine ⟨Window.stable_large (tolerance_ok hB).1 (by omega) (tolerance_ok hB).2.2.le hf,?_⟩
  rintro m hm ⟨z,hz⟩
  have hl := (necessary hn hr hd ha hm hB z f hz).trans_le (Nat.mul_le_mul_left _ (support_le z))
  exact (sufficient_length hn hs ht hu B).trans_lt
    ((Nat.mul_lt_mul_of_pos_left hl (by decide : 0 < 4112)).trans_eq (by ring))
end QGCT.Agreement
