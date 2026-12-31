module

public import QGCT.Circle.Projective
public import QGCT.Marked.Nonintegral

/-!
# Isolating a chosen mode from finitely many consecutive windows
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Circle


variable {r d : ℕ} {x p : Fin r → ℂ}

def applyWindow (f : Fin d → ℂ) (u : ℕ → ℂ) (s j : ℕ) :=
  ∑ k, u (s+k.val-j + (j-(s+k.val))) * f k

theorem forward_window {f : Fin d → ℂ} {s j : ℕ} (hs : j ≤ s) :
    applyWindow f (Marked.output x p) s j =
      ∑ i, (p i * x i ^ (s-j)) * ∑ k, x i ^ k.val * f k := by
  simp only [applyWindow,Marked.output,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show s+k.val-j + (j-(s+k.val)) = s-j + k.val from by omega,pow_add]
  ring

theorem reverse_window {f : Fin d → ℂ} {s j : ℕ} (hs : s+(d-1) ≤ j) :
    applyWindow f (Marked.output x p) s j =
      ∑ i, (p i * x i ^ (j-(s+(d-1)))) * ∑ k, x i ^ k.rev.val * f k := by
  simp only [applyWindow,Marked.output,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hr : k.rev.val = d-(k.val+1) := rfl
  rw [show s+k.val-j + (j-(s+k.val)) = j-(s+(d-1)) + k.rev.val from by omega,pow_add]
  ring

theorem middle_window (f : Fin d → ℂ) (u : ℕ → ℂ) (s j : ℕ) :
    applyWindow f u s (s+j) = applyWindow f u 0 j := by
  refine sum_congr rfl fun k _ => ?_
  congr 2
  omega

structure Isolates (f : Fin d → ℂ) (u : ℕ → ℂ) (a : ℂ) : Prop where
  left : ∀ s j, j ≤ s → applyWindow f u s j = a ^ (s-j)
  right : ∀ s j, s+(d-1) ≤ j → applyWindow f u s j = 0

theorem isolates (hi : Function.Injective x) (hx : ∀ i, ‖x i‖ < 1) (i : Fin r)
    (hp : p i ≠ 0) : ∃ f : Fin (2*r) → ℂ, Isolates f (Marked.output x p) (x i) := by
  obtain ⟨f,hl,hr⟩ := directions hi hx i (p i)⁻¹
  refine ⟨f,⟨fun s j hj => ?_,fun s j hj => ?_⟩⟩
  · rw [forward_window hj]
    simp_rw [hl]
    simp [mul_ite]
    rw [mul_right_comm,mul_inv_cancel₀ hp,one_mul]
  · rw [reverse_window hj]
    simp only [hr,mul_zero,sum_const_zero]

end QGCT.Circle
