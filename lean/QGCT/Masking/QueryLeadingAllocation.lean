module

public import QGCT.Masking.QueryLeadingRoom

/-!
# Interpolation and the gate allocation

The two lower cutoffs have the same form. Ordinary certificates
pay for one bit at each specified point. Coherent tests require
all sparse tables and these pay up to r residual bits per point.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Leading

variable {D P p r s q u v w : ℕ}

def precision (P : ℕ) := 8*(P+1)

theorem precision_pos (P : ℕ) : 0 < precision P := by unfold precision; positivity

theorem allocation (hP : 0 < P) (hr : 0 < r) (hq : q ≤ quota P p s r) :
    r*((precision P+2)*q)+4*p*s ≤ precision P*p*s := by
  have hh := (quota_iff hr).mp hq
  have ht := quota_bound hP hr hq
  unfold precision
  linarith only [hh,ht,Nat.zero_le (p*s)]

theorem interpolation (D : ℕ) (hP : 0 < P) (hu : 0 < u) :
    ∀ᶠ p in atTop, ∀ r s : ℕ, Band D p r s → ∀ v, 0 < v → v ≤ D*p →
      Interpolates u p (quota P p s v) := by
  obtain ⟨w₀,h₀⟩ := partial_bound hu
  filter_upwards [eventually_ge_atTop (w₀*2^(D+2)),eventually_ge_atTop (2*D),
    eventually_ge_atTop ((u+2)*(D+2))] with p hw hp hl
  intro r s b v hv hv'
  have hh := quota_lower hP hp b.lower hv hv'
  have he : w₀ ≤ quota P p s v :=
    Nat.le_of_mul_le_mul_right (hw.trans (Nat.lt_two_pow_self.le.trans hh)) (by positivity)
  exact h₀ _ he p (D+2) (by nlinarith) hl hh

theorem classical_capacity (hP : 0 < P) (b : Band D p r s)
    (hr : 2*(p+15) ≤ 2^r) : quota P p s 1 ≤ 2^(p+r) := by
  have hq := quota_bound hP (by decide : 0 < 1) (le_refl (quota P p s 1))
  rw [one_mul] at hq
  exact hq.trans ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans (b.free hr).le)

theorem classical_allocation (hp : 0 < p) (hP : 0 < P) (hv : precision P*24*v ≤ s)
    (hw : precision P*p*w ≤ (precision P+2)*quota P p s 1+precision P*p*(24*v)) :
    w ≤ s := by
  have hh := allocation hP (by decide : 0 < 1) (le_refl (quota P p s 1))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (precision_pos P) hp)
  linarith only [hw,hh,Nat.mul_le_mul_left p hv,Nat.zero_le (p*s)]

theorem sparse_allocation (hp : 0 < p) (hP : 0 < P) (hr : 0 < r)
    (hs : 2^p ≤ s) (hv : v ≤ r)
    (hw : precision P*p*w ≤ v*((precision P+2)*quota P p s r)+4*p*2^p) :
    w ≤ s := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (precision_pos P) hp)
  exact hw.trans ((Nat.add_le_add (Nat.mul_le_mul_right _ hv) (Nat.mul_le_mul_left _ hs)).trans
    (allocation hP hr (le_refl _)))

end Coherent.Leading

end QGCT.Masking
