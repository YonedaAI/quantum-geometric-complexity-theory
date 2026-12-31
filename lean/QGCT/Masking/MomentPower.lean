module

public import QGCT.Masking.Readout

/-!
# Reading even powers from a single translated tensor

A frequency repeated 2j times contributes an even Fourier power.
Filling the other slots by the trivial character introduces only the
known signed mean. For odd-weight slices the degenerate balanced case
never requires a positive exponent.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Recovery

variable {n t j k ℓ d : ℕ}

abbrev tensor (n ℓ : ℕ) (f : BooleanFunction n) (xs : Fin ℓ → BitString n) := moment f xs

@[simp] theorem chi_zero (x : BitString n) : chi (origin n) x = 1 := by simp [chi,origin]

theorem support_zero (f : BooleanFunction n) : supportCoeff f (origin n) = Phase.count f := by
  simp [supportCoeff_eq,Phase.count]

theorem coeff_zero (f : BooleanFunction n) :
    coeff f (origin n) = (2:ℤ)^n - 2 * Phase.count f := by
  simp [coeff,sign_sum]

theorem coeff_nonzero (f : BooleanFunction n) {w : BitString n} (hw : w ≠ origin n) :
    coeff f w = -2 * supportCoeff f w := by
  have hz : ∑ x, chi w x = 0 := by simpa [hw] using orthogonality w (origin n)
  have he (x : BitString n) : zs (f x) * chi w x = chi w x - 2 * (indicator f x * chi w x) := by
    cases h : f x <;> simp [indicator,h]
    ring
  simp only [coeff,he,sum_sub_distrib,hz,← mul_sum,supportCoeff]
  ring

theorem character_readout (w : Fin ℓ → BitString n) (hw : ∀ a, ∏ i, chi (w i) a = 1) :
    Readout (tensor n ℓ) t 1 (fun f => ∏ i, (coeff f (w i) : ℝ)) := by
  let W (xs : Fin ℓ → BitString n) : ℝ := ∏ i, (chi (w i) (xs i) : ℝ)
  have h : Readout (tensor n ℓ) t 1 (fun f => ∑ xs, W xs * moment f xs) :=
    Readout.sum _ (fun xs f => W xs * moment f xs)
      fun xs _ => (Readout.coord xs).scale _
  apply (h.scale ((2:ℝ)^n)⁻¹).congr
  intro f _
  have he := congrArg (fun z : ℤ => (z : ℝ)) (tensor_coeff f w hw)
  push_cast at he
  simp only [zmoment_cast] at he
  dsimp only [W]
  rw [← inv_mul_cancel_left₀ (by positivity : (2:ℝ)^n ≠ 0) (∏ i, (coeff f (w i) : ℝ)),← he]
  exact congrArg (_ * ·) (sum_congr rfl fun _ _ => mul_comm _ _)

theorem repeated_readout (w : BitString n) (j d : ℕ) :
    Readout (tensor n (2*j+d)) t 1 (fun f =>
      (coeff f w : ℝ)^(2*j) * ((2:ℝ)^n - 2*t)^d) := by
  let r := Fin.append (fun _ : Fin (2*j) => w) (fun _ : Fin d => origin n)
  have hr (a : BitString n) : ∏ i, chi (r i) a = 1 := by
    rw [Fin.prod_univ_add]
    simp [r,Fin.append_left,Fin.append_right,pow_mul]
  apply (character_readout r hr).congr
  intro f hf
  rw [Fin.prod_univ_add]
  simp [r,Fin.append_left,Fin.append_right,coeff_zero,hf]

theorem unbalanced_of_odd (ho : Odd t) (ht : 2 ≤ t) : 2^n ≠ 2*t := by
  intro he
  cases n with
  | zero => simp at he; omega
  | succ n =>
    rw [pow_succ'] at he
    have hh : 2^n = t := Nat.eq_of_mul_eq_mul_left (by decide) he
    cases n with
    | zero => simp at hh; omega
    | succ n =>
      rw [pow_succ] at hh
      obtain ⟨k,hk⟩ := ho
      omega

theorem small_power (ho : Odd t) (hj : j ≤ ℓ/2) (ht : j ≤ t/2) (w : BitString n) :
    Readout (tensor n ℓ) t 1 (fun f => ((supportCoeff f w : ℝ)^2)^j) := by
  by_cases hz : j = 0
  · simp only [hz,pow_zero]
    exact Readout.const _
  by_cases hw : w = origin n
  · subst w
    apply (Readout.const (((t:ℝ)^2)^j)).congr
    intro f hf
    simp [support_zero,hf]
  have hn : (2:ℝ)^n - 2*t ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast unbalanced_of_odd (n := n) ho (by omega))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 2*j ≤ ℓ by omega)
  let c := (-2:ℝ)^(2*j) * ((2:ℝ)^n - 2*t)^d
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hn)
  apply ((repeated_readout w j d).scale c⁻¹).congr
  intro f _
  rw [coeff_nonzero f hw]
  push_cast
  conv_rhs => rw [← inv_mul_cancel_left₀ hc (((supportCoeff f w : ℝ)^2)^j)]
  apply congrArg (c⁻¹ * ·)
  rw [mul_pow,← pow_mul]
  unfold c
  ring

theorem power_readout (ho : Odd t) (hj : j ≤ ℓ/2*d) (ht : j ≤ t/2) (w : BitString n) :
    Readout (tensor n ℓ) t d (fun f => ((supportCoeff f w : ℝ)^2)^j) := by
  induction d generalizing j with
  | zero =>
    simp at hj
    simp only [hj,pow_zero]
    exact Readout.const _
  | succ d ih =>
    rw [Nat.mul_succ] at hj
    have hl := ih (j := j-ℓ/2) (by omega) (by omega)
    have hr := small_power (ℓ := ℓ) (j := min j (ℓ/2)) ho (by omega) (by omega) w
    apply (hl.mul hr).congr
    intro f _
    rw [← pow_add,show j-ℓ/2+min j (ℓ/2) = j by omega]

end Recovery

end QGCT.Masking
