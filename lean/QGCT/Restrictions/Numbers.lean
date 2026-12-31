module

public import QGCT.Restrictions.Model
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit parity and gate estimates from width twenty-one
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Restrictions

open Cuts Locality Masking Moments
open Masking.Rigidity

variable {n m k r d : ℕ}

theorem miss_step (hk : 3 ≤ k) :
    missCap (4*(k+1)) (k+1) (16^(k+1)) ≤ missCap (4*k) k (16^k) := by
  unfold missCap
  push_cast
  have hp : (3:ℝ) ≤ k := by exact_mod_cast hk
  have ht : ((4*((k:ℝ)+1)+1)*2)*(3/4) ≤ (4*k+1)*2 := by linarith
  have hh : ((4*((k:ℝ)+1)+1)*2)*(1/16) ≤ (4*k+1)*2 := by linarith
  rw [pow_succ,pow_succ]
  have he : 8/((16:ℝ)^k*16) = (1/16)*(8/16^k) := by ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ (3/4:ℝ)^k),
    mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 8/(16:ℝ)^k)]

theorem small_miss (hk : 21 ≤ k) : missCap (4*k) k (16^k) ≤ 1/2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [missCap]
  | succ k h ih => exact (miss_step (by omega : 3 ≤ k)).trans ih

theorem small_cap (k : ℕ) : cap k ≤ 1920*(k:ℝ)^2 / 4^k := by
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3
  rw [← Real.exp_natCast_mul] at hh
  norm_num at hh
  unfold cap
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
    (sq_nonneg _)) (by positivity)

def cutoff (k : ℕ) := boundary (4*k) (16^k)

theorem lower (hk : 21 ≤ k) (hn : cutoff k ≤ n) :
    ∃ (I : Type) (_ : Fintype I) (p : Model n I),
      (∀ i, (p.row i).points.card ≤ k) ∧
      (∀ i S T, (p.row i).value (S ∪ T) + (p.row i).value (S ∩ T) ≤
        (p.row i).value S + (p.row i).value T) ∧
      (4:ℝ)^k / (3840 * (k:ℝ)^2) ≤ p.total univ (inputs n) (Cslib.parity n) := by
  have hp : 0 < k := by omega
  obtain ⟨S,hS⟩ := schedule (by omega : 0 < 4*k)
    (le_trans (by decide : 2 ≤ 16) (Nat.le_self_pow hp.ne' _))
    (by rw [pow_mul]; norm_num) hn
  have hB : (0:ℝ) < 1920*(k:ℝ)^2 / 4^k := by positivity
  have hc := (cap_bound k).trans (small_cap k)
  refine ⟨Sample n (4*k) k,inferInstance,S.model n k hB hc,width,?_,?_⟩
  · exact fun a u v => submodular a _ (div_nonneg ((S.tests n k).pos a) hB.le) u v
  apply le_trans _ (S.bill hS hB hc)
  rw [le_div_iff₀ hB]
  have he : (4:ℝ)^k / (3840 * (k:ℝ)^2) * (1920*(k:ℝ)^2 / 4^k) = 1/2 := by
    field_simp
    ring
  rw [he]
  linarith [small_miss hk]

end QGCT.Restrictions
