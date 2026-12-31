module

public import QGCT.Masking.QueryLeadingInterior

/-!
# Uniform interpolation away from the two endpoints

Both lower cutoffs are large enough for partial synthesis, even
when p/r tends to zero or infinity. The main loss in replacing
the logarithm of the support size by p is bounded by width(n).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Leading

variable {K p r s q v P u : ℕ}

theorem Interior.square (h : Interior K p r s) (hk : 2 ≤ K) :
    2^width (p+r) * 2^width (p+r) ≤ 2^p := by
  rw [← pow_add,← two_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right _ hk).trans h.first)

theorem Interior.paid (h : Interior K p r s) (hk : 2 ≤ K) (hu : u*24 ≤ K) :
    u*24*(p+r) ≤ s := by
  have hh := hu.trans h.kp
  have hw := width_le (p+r)
  exact (Nat.mul_le_mul (by omega) (by omega)).trans ((h.square hk).trans h.lower)

theorem Interior.large (h : Interior K p r s) (hP : 0 < P)
    (hv : 0 < v) (hv' : v ≤ p+r) :
    2^p ≤ quota P p s v * 2^width (p+r) := by
  let q := quota P p s v
  have hp := h.band.pos
  have hs := h.size
  have hq : 1 ≤ q := by
    apply (quota_iff hv).mpr
    rw [mul_one]
    calc
      _ ≤ 2*P*v := by gcongr; omega
      _ = P*(2*v) := by ring
      _ ≤ P*(p*s) := Nat.mul_le_mul_left _ ((show 2*v ≤ s by omega).trans
        (Nat.le_mul_of_pos_left _ hp))
  have hf : P*(p*s) < (P+1)*v*(q+1) := Nat.lt_mul_div_succ _ (by positivity)
  apply Nat.le_of_mul_le_mul_left _ hP
  calc
    _ ≤ P*(p*s) := Nat.mul_le_mul_left _ (h.lower.trans (Nat.le_mul_of_pos_left _ hp))
    _ ≤ (P+1)*v*(q+1) := hf.le
    _ ≤ 2*P*(p+r)*(2*q) := by gcongr <;> omega
    _ = P*(q*(4*(p+r))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by have := width_le (p+r); omega))

theorem Interior.interpolates (hP : 0 < P) (hu : 0 < u) :
    ∀ᶠ K in atTop, ∀ p r s, Interior K p r s → ∀ v, 0 < v → v ≤ p+r →
      Interpolates u p (quota P p s v) := by
  obtain ⟨w₀,h₀⟩ := partial_bound hu
  filter_upwards [eventually_ge_atTop w₀,eventually_ge_atTop (u+2)] with K hw hk
  intro p r s h v hv hv'
  have hq := h.large hP hv hv'
  have hh := (Nat.mul_le_mul_right _ hk).trans h.first
  have hw' : w₀ ≤ 2^width (p+r) :=
    ((hw.trans h.kp).trans (by omega)).trans (width_le _)
  have hw'' := (Nat.mul_le_mul_right _ hw').trans (h.square (by omega))
  have h₁ := Nat.le_of_mul_le_mul_right (hw''.trans hq) (by positivity)
  exact h₀ _ h₁ p _ (by nlinarith [width_pos (p+r)]) hh hq

theorem broad_capacity (hr : 0 < r) (hP : 0 < P) (hu : s < 2^(p+1)) :
    limit P p s r ≤ 2^(p+buffer p r) := by
  have hh := (limit_iff hP hr).mp (le_refl (limit P p s r))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hP hr)
  rw [mul_assoc]
  apply hh.trans
  rw [pow_add]
  rw [pow_succ] at hu
  calc
    _ ≤ 2*P*(p*(2^p*2)) := by gcongr; omega
    _ = P*(2^p*(4*p)) := by ring
    _ ≤ P*(2^p*(r*2^buffer p r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (buffer_lower hr))
    _ = _ := by ring

end Coherent.Leading

end QGCT.Masking
