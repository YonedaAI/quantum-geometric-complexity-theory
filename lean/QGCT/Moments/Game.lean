module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite games with uniform small supports

A response to each positive weighting of the rows can be turned into
a short list of columns controlling all rows at once. The argument
uses the elementary quadratic remainder estimate for the exponential.
In particular, a dual test can be an empirical list of inputs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open Real (exp)

namespace QGCT.Moments.Game

variable {I J : Type*} {a η : ℝ} {m n : ℕ}

theorem exp_quadratic {z : ℝ} (hη : 0 < η) (h₁ : η ≤ 1) (hz : |z| ≤ 1) :
    exp (η*z) ≤ 1 + η*z + η^2 := by
  have hu : |η*z| ≤ η := by
    rw [abs_mul, abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le hz
  have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hu.trans h₁))
  linarith only [h,sq_le_sq.mpr (hu.trans (le_abs_self η))]

variable [Fintype I]

def Responds (A : I → J → ℝ) (a : ℝ) : Prop :=
  ∀ w : I → ℝ, (∀ i, 0 < w i) → ∃ j, ∑ i, w i * A i j ≤ a * ∑ i, w i

theorem update {A : I → J → ℝ} (hA : ∀ i j, |A i j| ≤ 1)
    (hη : 0 < η) (h₁ : η ≤ 1) {w : I → ℝ} (hw : ∀ i, 0 < w i)
    {j : J} (hj : ∑ i, w i * A i j ≤ a * ∑ i, w i) :
    ∑ i, w i * exp (η*A i j) ≤ (∑ i, w i) * exp (η*a+η^2) := by
  calc
    _ ≤ ∑ i, w i * (1 + η*A i j + η^2) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (exp_quadratic hη h₁ (hA i j)) (hw i).le
    _ = (∑ i, w i) * (1+η^2) + η * ∑ i, w i*A i j := by
      rw [sum_mul, Finset.mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ (∑ i, w i) * (η*a+η^2+1) := by
      linarith only [mul_le_mul_of_nonneg_left hj hη.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (sum_nonneg fun i _ => (hw i).le)

def value (A : I → J → ℝ) (v : Fin m → J) (η : ℝ) (i : I) :=
  exp (η * ∑ t, A i (v t))

theorem schedule {A : I → J → ℝ} (hA : ∀ i j, |A i j| ≤ 1)
    (hη : 0 < η) (h₁ : η ≤ 1) (h : Responds A a) (m : ℕ) :
    ∃ v : Fin m → J, ∑ i, value A v η i ≤ (Fintype.card I : ℝ) * exp (m*(η*a+η^2)) := by
  induction m with
  | zero => exact ⟨Fin.elim0,by simp [value]⟩
  | succ m ih =>
    obtain ⟨v,hv⟩ := ih
    have hw (i : I) : 0 < value A v η i := Real.exp_pos _
    obtain ⟨j,hj⟩ := h _ hw
    refine ⟨Fin.cons j v,?_⟩
    have he (i : I) : value A (Fin.cons j v) η i = value A v η i * exp (η*A i j) := by
      simp [value, Fin.sum_univ_succ, mul_add, Real.exp_add, mul_comm]
    simp only [he]
    rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ← mul_assoc]
    exact (update hA hη h₁ hw hj).trans
      (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le)

theorem uniform {A : I → J → ℝ} (hA : ∀ i j, |A i j| ≤ 1)
    (hη : 0 < η) (h₁ : η ≤ 1) (h : Responds A a)
    (hc : Fintype.card I ≤ 2^n) (hm : (n:ℝ) < m * η^2) :
    ∃ v : Fin m → J, ∀ i : I, ∑ t, A i (v t) < m*(a+2*η) := by
  obtain ⟨v,hv⟩ := schedule hA hη h₁ h m
  refine ⟨v, fun i => ?_⟩
  have hcard : (Fintype.card I:ℝ) ≤ exp n := by
    have he : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he n
    rw [← Real.exp_natCast_mul,mul_one] at h'
    exact le_trans (by exact_mod_cast hc) h'
  have hstep := (single_le_sum (f := value A v η) (fun _ _ => (Real.exp_pos _).le)
    (mem_univ i)).trans (hv.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le))
  rw [value, ← Real.exp_add, Real.exp_le_exp] at hstep
  apply lt_of_mul_lt_mul_left _ hη.le
  linarith only [hstep,hm]

/-- Number of samples to control a family of size at most 2^n. -/
def samples (B n : ℕ) : ℕ := (4*B)^2*(n+1)

def rate (B : ℕ) : ℝ := (4*(B:ℝ))⁻¹

variable {B : ℕ}

theorem rate_pos (hB : 0 < B) : 0 < rate B := by unfold rate; positivity

theorem rate_le (hB : 0 < B) : rate B ≤ 1 := by
  have h : (1:ℝ) ≤ B := by exact_mod_cast hB
  exact inv_le_one_of_one_le₀ (by linarith : (1:ℝ) ≤ 4*B)

theorem rate_samples (hB : 0 < B) (n : ℕ) :
    (n:ℝ) < (samples B n:ℝ)*(rate B)^2 := by
  have h : (samples B n:ℝ)*(rate B)^2 = (n:ℝ)+1 := by
    unfold samples rate
    push_cast
    field_simp
  rw [h]; linarith

end QGCT.Moments.Game
