module

public import QGCT.Response.Spacing

/-!
# Two short time averages of a finite frequency signal

The squared modulus is integrated over a square. Its pushforward on
the time axis is a triangular window. The off-diagonal kernel decays
as the inverse square of a frequency difference.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset intervalIntegral
open scoped ComplexConjugate

namespace QGCT.Response

def phase (u t : ℝ) := Complex.exp (((u*t:ℝ):ℂ)*Complex.I)

@[simp] theorem norm_phase (u t : ℝ) : ‖phase u t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_sum (u s t : ℝ) : phase u (s+t) = phase u s * phase u t := by
  simp only [phase,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_diff (u v t : ℝ) : phase u t * conj (phase v t) = phase (u-v) t := by
  simp only [phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,sub_mul,Complex.ofReal_sub]
  congr 1
  ring

def kernel (h u : ℝ) := ∫ t in (0:ℝ)..h, phase u t

@[simp] theorem kernel_zero (h : ℝ) : kernel h 0 = (h:ℂ) := by
  simp [kernel,phase,Complex.real_smul]

theorem kernel_bound (h : ℝ) {u : ℝ} (hu : u ≠ 0) : ‖kernel h u‖ ≤ 2 / |u| := by
  have hE (t : ℝ) : phase u t = Complex.exp ((u * Complex.I) * (t:ℂ)) := by
    unfold phase
    rw [Complex.ofReal_mul,mul_right_comm]
  have hn : (u:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hu) Complex.I_ne_zero
  unfold kernel
  simp_rw [hE]
  rw [integral_exp_mul_complex hn,← hE h,← hE 0,norm_div,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right
    ((norm_sub_le _ _).trans (by simp; norm_num)) (abs_nonneg _)

def pulse (s : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :=
  ∑ i ∈ s, a i * phase (energy i) t

def window (s : Finset ℕ) (a : ℕ → ℂ) (h : ℝ) :=
  ∫ x in (0:ℝ)..h, ∫ y in (0:ℝ)..h, ((‖pulse s a (x+y)‖^2:ℝ):ℂ)

def difference (i j : ℕ) : ℝ := (energy i:ℝ) - energy j

theorem pulse_product (s : Finset ℕ) (a : ℕ → ℂ) (x y : ℝ) :
    ((‖pulse s a (x+y)‖^2:ℝ):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (a i * conj (a j) * phase (difference i j) x) *
        phase (difference i j) y := by
  rw [Complex.sq_norm,← Complex.mul_conj,pulse,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,mul_mul_mul_comm,phase_diff,phase_sum,difference]
  ring

theorem integrate_pair {ι : Type} (s : Finset ι) (f : ι → ι → ℝ → ℂ)
    (hc : ∀ i j, Continuous (f i j)) (h : ℝ) :
    (∫ t in (0:ℝ)..h, ∑ i ∈ s, ∑ j ∈ s, f i j t) =
      ∑ i ∈ s, ∑ j ∈ s, ∫ t in (0:ℝ)..h, f i j t := by
  rw [integral_finsetSum (fun i _ => (continuous_finsetSum _ (fun j _ => hc i j)).intervalIntegrable _ _)]
  exact sum_congr rfl fun i _ => integral_finsetSum
    (fun j _ => (hc i j).intervalIntegrable _ _)

theorem integrated (s : Finset ℕ) (a : ℕ → ℂ) (h : ℝ) :
    window s a h = ∑ i ∈ s, ∑ j ∈ s,
      a i * conj (a j) * kernel h (difference i j)^2 := by
  have h₁ (x : ℝ) :
      (∫ y in (0:ℝ)..h, ((‖pulse s a (x+y)‖^2:ℝ):ℂ)) =
        ∑ i ∈ s, ∑ j ∈ s, (a i * conj (a j) * kernel h (difference i j)) *
          phase (difference i j) x := by
    simp_rw [pulse_product]
    rw [integrate_pair s (fun i j y => a i * conj (a j) * phase (difference i j) x *
      phase (difference i j) y) (by intros; unfold phase; fun_prop)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [integral_const_mul,kernel,mul_right_comm]
  unfold window
  simp_rw [h₁]
  rw [integrate_pair s (fun i j x => a i * conj (a j) * kernel h (difference i j) *
    phase (difference i j) x) (by intros; unfold phase; fun_prop)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,kernel,sq,mul_assoc]

end QGCT.Response
