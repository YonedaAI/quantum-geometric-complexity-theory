module

public import QGCT.Marked.Denominators
public import Mathlib.Data.Nat.Factorization.Root

/-!
# Finite mixtures and simultaneous denominator growth

A fixed rational linear filter extracts each pure power from consecutive
values. Its cost in denominators is independent of the observation time.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


variable {r : ℕ}

def bank {I : Type*} [Fintype I] (u : I → ℚ) := univ.lcm fun i => (u i).den

theorem bank_pos {I : Type*} [Fintype I] (u : I → ℚ) : 0 < bank u :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _)

theorem divides_bank {I : Type*} [Fintype I] (u : I → ℚ) (i : I) : (u i).den ∣ bank u :=
  Finset.dvd_lcm (f := fun j => (u j).den) (mem_univ i)

theorem filter_den {I : Type*} [Fintype I] (u v : I → ℚ) (A B : ℕ)
    (hu : ∀ i, (u i).den ∣ A) (hv : ∀ i, (v i).den ∣ B) :
    (∑ i, u i * v i).den ∣ A * B := by
  rw [← clears,Rat.cast_sum,mul_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [Nat.cast_mul,Rat.cast_mul,mul_mul_mul_comm]
  exact ((clears _ _).mpr (hu i)).mul ((clears _ _).mpr (hv i))

def signal (x c : Fin r → ℚ) (n : ℕ) := ∑ i, c i * x i ^ n

theorem start_den (x c : Fin r → ℚ) {t j : ℕ} (h : j ≤ t) :
    (signal x c j).den ∣ bank c * bank x ^ t := by
  refine filter_den c (fun i => x i ^ j) _ _ (divides_bank _) fun i => ?_
  rw [Rat.den_pow]
  exact (pow_dvd_pow_of_dvd (divides_bank x i) j).trans (Nat.pow_dvd_pow _ h)

def filters (x c : Fin r → ℚ) (i j : Fin r) :=
  (c i)⁻¹ * ((vandermonde x)ᵀ)⁻¹ i j

theorem extract {x c : Fin r → ℚ} (hx : Function.Injective x) (hc : ∀ i, c i ≠ 0)
    (i : Fin r) (t : ℕ) :
    (∑ j : Fin r, filters x c i j * signal x c (t+j.val)) = x i ^ t := by
  let B := (vandermonde x)ᵀ
  let y : Fin r → ℚ := fun k => c k * x k ^ t
  have hd : IsUnit B.det := by
    rw [show B = (vandermonde x)ᵀ from rfl,det_transpose]
    exact isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hx)
  have he (j : Fin r) : signal x c (t+j.val) = (B *ᵥ y) j := by
    unfold signal
    refine sum_congr rfl fun k _ => ?_
    simp only [B,y,transpose_apply,vandermonde_apply,pow_add]
    ring
  unfold filters
  simp_rw [he,mul_assoc,← mul_sum]
  change (c i)⁻¹ * (B⁻¹ *ᵥ (B *ᵥ y)) i = _
  rw [mulVec_mulVec,nonsing_inv_mul _ hd,one_mulVec]
  exact inv_mul_cancel_left₀ (hc i) _

def charge (x c : Fin r → ℚ) := bank fun ij : Fin r × Fin r => filters x c ij.1 ij.2

theorem end_den {x c : Fin r → ℚ} (hx : Function.Injective x) (hc : ∀ i, c i ≠ 0)
    {t B : ℕ} (h : ∀ j : Fin r, (signal x c (t+j.val)).den ∣ B) :
    bank x ^ t ∣ charge x c * B := by
  rw [Nat.pow_dvd_iff_dvd_floorRoot]
  apply Finset.lcm_dvd
  intro i _
  rw [← Nat.pow_dvd_iff_dvd_floorRoot,← Rat.den_pow,← extract hx hc i t]
  exact filter_den (filters x c i) (fun j => signal x c (t+j.val)) _ _
    (fun j => divides_bank (fun ij : Fin r × Fin r => filters x c ij.1 ij.2) (i,j)) h

end QGCT.Marked
