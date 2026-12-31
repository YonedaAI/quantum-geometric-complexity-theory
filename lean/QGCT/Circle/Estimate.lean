module

public import QGCT.Circle.Radial

/-!
# A discriminant inequality for the nodal polynomial

The cost of adding k extra rows is paid for by the Vandermonde
determinant bound on n+k points.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


variable {n k : ℕ} {u : ℂ} {z : Fin n → ℂ}

def mass (z : Fin n → ℂ) (u : ℂ) := ∏ i, ‖u - z i‖

theorem mass_nonneg (z : Fin n → ℂ) (u : ℂ) : 0 ≤ mass z u :=
  prod_nonneg fun _ _ => norm_nonneg _

theorem mass_pad (hn : 0 < n) (hk : k ≤ n) (hu : ‖u‖ = 1) (hz : ∀ i, ‖z i‖ = 1)
    (i : Fin k) : mass z u / 2 ≤ mass z (pad n u i) := by
  obtain ⟨ha,hb,hc⟩ := radius hn (i.isLt.le.trans hk)
  calc
    _ = 1/2 * mass z u := by ring
    _ ≤ shrink n i.val ^ n * mass z u := mul_le_mul_of_nonneg_right hc (mass_nonneg z _)
    _ = ∏ j, shrink n i.val * ‖u - z j‖ := by simp [prod_mul_distrib,mass]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => mul_nonneg ha (norm_nonneg _))
      fun j _ => contract hu (hz j) _ ha hb

theorem joined (hn : 0 < n) (hk : k ≤ n) (hu : ‖u‖ = 1) (hz : ∀ i, ‖z i‖ = 1) :
    delta z * step n ^ (k*k) * (mass z u / 2) ^ (2*k) ≤ (2 * (n : ℝ)) ^ (4*n) := by
  let w : Fin k → ℂ := pad n u
  have he : (mass z u / 2)^k ≤ ∏ j, mass z (w j) := by
    rw [show (mass z u / 2)^k = ∏ _ : Fin k, mass z u / 2 by simp [div_pow]]
    refine prod_le_prod₀ (fun _ _ => div_nonneg (mass_nonneg z u) (by norm_num : (0:ℝ) ≤ 2)) fun i _ => ?_
    exact mass_pad hn hk hu hz i
  have hD := disk (z := Sum.elim z w) (by
    rintro (i|i)
    · exact (hz i).le
    · exact pad_norm hn hk hu i)
  rw [delta_add,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hD
  apply le_trans _ (hD.trans ?_)
  · rw [mul_comm 2 k,pow_mul _ k 2]
    have ht : 0 ≤ step n := by unfold step; positivity
    apply mul_le_mul (mul_le_mul_of_nonneg_left (pad_delta (k := k) hn hu) (delta_nonneg z))
      (pow_le_pow_left₀ (pow_nonneg (div_nonneg (mass_nonneg z u) (by norm_num : (0:ℝ) ≤ 2)) k) he _) (sq_nonneg _)
    exact mul_nonneg (delta_nonneg _) (delta_nonneg _)
  · rw [← pow_mul]
    have hB : 1 ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*n)
    have hh : ((n+k : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n+k ≤ 2*n)
    exact (pow_le_pow_left₀ (by positivity) hh _).trans (pow_le_pow_right₀ hB (by omega))

theorem estimate (hn : 0 < n) (hk : k*k ≤ n) (hu : ‖u‖ = 1) (hz : ∀ i, ‖z i‖ = 1)
    {d : ℕ} (hd : 1 ≤ delta z * (2 * (n : ℝ)) ^ (d*n)) :
    mass z u ^ (2*k) ≤ (2 * (n : ℝ)) ^ ((8+d)*n) := by
  let B := 2 * (n : ℝ)
  have hB : 2 ≤ B := by unfold B; exact_mod_cast (by omega : 2 ≤ 2*n)
  have h1 : 1 ≤ B := by linarith
  have h0 : 0 < B := by linarith
  have hk' : k ≤ n := by nlinarith
  have he := joined hn hk' hu hz
  change delta z * (B ^ 2)⁻¹ ^ (k*k) * (mass z u / 2) ^ (2*k) ≤ B ^ (4*n) at he
  rw [inv_pow,div_pow,← div_eq_mul_inv,div_mul_div_comm] at he
  have hh := (div_le_iff₀ (by positivity)).mp he
  calc
    _ ≤ delta z * (mass z u ^ (2*k)) * B ^ (d*n) := by
      rw [mul_right_comm]
      exact le_mul_of_one_le_left (pow_nonneg (mass_nonneg _ _) _) hd
    _ ≤ B ^ (4*n) * ((B^2)^(k*k) * 2^(2*k)) * B^(d*n) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ B ^ (4*n) * ((B^2)^(k*k) * B^(2*k)) * B^(d*n) := by gcongr
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_add]
      apply pow_le_pow_right₀ h1
      nlinarith

end QGCT.Circle
