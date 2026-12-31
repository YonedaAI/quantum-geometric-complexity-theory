module

public import QGCT.Masking.Translation
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# An elementary Bernstein bound at the center of a real grid

A polynomial q of degree less than k has square of degree below 2k.
The centered 2k-th difference of that square vanishes. Bounding
the other binomial coefficients by the middle one gives a sum of
inverse squares when the available bound is on x q(x).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise.Center

variable {k : ℕ} {M : ℝ}

def weight (k i : ℕ) : ℝ := (-1:ℝ)^(2*k-i) * ↑((2*k).choose i)

def point (k i : ℕ) : ℝ := ((i:ℝ)-k) / (2*k)

@[simp] theorem weight_abs (k i : ℕ) : |weight k i| = ((2*k).choose i : ℝ) := by
  simp [weight,abs_mul,abs_pow]

theorem weight_le (k i : ℕ) : |weight k i| ≤ (k.centralBinom : ℝ) := by
  rw [weight_abs]
  exact_mod_cast Nat.choose_le_centralBinom i k

@[simp] theorem weight_middle (k : ℕ) : |weight k k| = (k.centralBinom : ℝ) :=
  weight_abs _ _

theorem vanishes {j : ℕ} (h : j < 2*k) :
    ∑ i ∈ range (2*k+1), weight k i * (point k i)^j = 0 := by
  have he := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℝ) h) (-(k:ℝ))
  rw [fwdDiff_iter_eq_sum_shift] at he
  simp only [zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,nsmul_eq_mul,mul_one,Pi.zero_apply] at he
  simp only [point,div_pow,← mul_div_assoc,sub_eq_neg_add,weight]
  simp only [div_eq_mul_inv]
  rw [← sum_mul,he,zero_mul]

theorem inverse_squares (k : ℕ) : ∑ j ∈ range k, 1 / ((j:ℝ)+1)^2 ≤ 2 := by
  suffices ∑ j ∈ range k, 1 / ((j:ℝ)+1)^2 ≤ 2 - 2 / ((k:ℝ)+1) from
    this.trans (sub_le_self _ (by positivity))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    apply (add_le_add_left ih _).trans
    push_cast
    field_simp
    linarith

theorem centered (k : ℕ) (F : ℕ → ℝ) (h : ∑ i ∈ range (2*k+1), F i = 0) :
    |F k| ≤ (∑ j ∈ range k, |F (k-1-j)|) + ∑ j ∈ range k, |F (k+(j+1))| := by
  rw [show 2*k+1 = k+(k+1) by omega,sum_range_add,sum_range_succ'] at h
  rw [sum_range_reflect (fun i => |F i|) k]
  have hh : F k = -((∑ j ∈ range k, F j) + ∑ j ∈ range k, F (k+(j+1))) := by
    simp only [Nat.add_zero] at h
    linarith
  rw [hh,abs_neg]
  exact (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))

theorem point_left {j : ℕ} (hj : j < k) :
    |point k (k-1-j)| = ((j:ℝ)+1)/(2*k) := by
  rw [point,Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  rw [show (k:ℝ) - 1 - j - k = -(j+1) by ring,abs_div,abs_neg,
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]

theorem point_right (k j : ℕ) : |point k (k+(j+1))| = ((j:ℝ)+1)/(2*k) := by
  simp only [point,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_of_nonneg (by positivity :
    (0:ℝ) ≤ (j+1)/(2*k))]

theorem term {q : ℝ → ℝ} (hk : 0 < k) (h : ∀ t : ℝ, |t| ≤ 1/2 → |t*q t| ≤ M)
    {i j : ℕ} (hj : j < k) (he : |point k i| = ((j:ℝ)+1)/(2*k)) :
    |weight k i * (q (point k i))^2| ≤
      (k.centralBinom:ℝ) * (2*k*M)^2 * (1/((j:ℝ)+1)^2) := by
  have hl : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
  have hs : |point k i| ≤ 1/2 := by
    rw [he,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hh := h _ hs
  rw [abs_mul,he,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
  rw [abs_mul,abs_pow,mul_assoc]
  apply mul_le_mul (weight_le _ _) _ (by positivity) (by positivity)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith

theorem bound {q : ℝ → ℝ} (hk : 0 < k) (h : ∀ t : ℝ, |t| ≤ 1/2 → |t*q t| ≤ M)
    (he : ∑ i ∈ range (2*k+1), weight k i * q (point k i)^2 = 0) :
    |q 0| ≤ 4*k*M := by
  let C := (k.centralBinom:ℝ) * (2*k*M)^2
  have hC : 0 ≤ C := by unfold C;positivity
  have hh := centered k (fun i => weight k i * (q (point k i))^2) he
  rw [show point k k = 0 by simp [point],abs_mul,weight_middle,abs_pow] at hh
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0 (by norm_num))
  have hc : ∑ j ∈ range k, C * (1/((j:ℝ)+1)^2) ≤ C*2 := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (inverse_squares k) hC
  have ht := hh.trans (add_le_add
    ((sum_le_sum fun j hj => term hk h (mem_range.mp hj) (point_left (mem_range.mp hj))).trans hc)
    ((sum_le_sum fun j hj => term hk h (mem_range.mp hj) (point_right k j)).trans hc))
  have hp : 0 < (k.centralBinom:ℝ) := by exact_mod_cast Nat.centralBinom_pos k
  have hsq : |q 0|^2 ≤ (4*k*M)^2 := by
    apply le_of_mul_le_mul_left _ hp
    exact ht.trans (by apply le_of_eq; unfold C; ring)
  exact le_of_sq_le_sq hsq (by positivity)

theorem polynomial {I : Type*} (s : Finset I) (c : I → ℝ) (j : I → ℕ)
    (hk : 0 < k) (hd : ∀ u ∈ s, j u < k)
    (h : ∀ t : ℝ, |t| ≤ 1/2 → |t * ∑ u ∈ s, c u * t^j u| ≤ M) :
    |∑ u ∈ s, c u * (0:ℝ)^j u| ≤ 4*k*M := by
  apply bound (q := fun t => ∑ u ∈ s, c u * t^j u) hk h
  have hl (t : ℝ) : (∑ u ∈ s, c u * t^j u)^2 =
      ∑ u ∈ s, ∑ v ∈ s, (c u * c v) * t^(j u+j v) := by
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by rw [pow_add,mul_mul_mul_comm]
  simp only [hl,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun u hu => ?_
  rw [sum_comm]
  refine sum_eq_zero fun v hv => ?_
  have he := vanishes (k := k) (j := j u + j v) (by have := hd u hu;have := hd v hv;omega)
  simp_rw [mul_left_comm (weight k _) (c u * c v)]
  rw [← mul_sum,he,mul_zero]

end Noise.Center

end QGCT.Masking
