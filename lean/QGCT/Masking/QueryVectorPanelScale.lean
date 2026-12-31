module

public import QGCT.Masking.QueryVectorPanelRank

/-!
# Natural-number estimates for loss of product rows
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

variable {μ c z : ℕ}

theorem loss_bounds (h : μ≤N) (d : ℕ) :
    μ * d * (N-μ)^(d-1) ≤ N^d - (N-μ)^d ∧
    N^d - (N-μ)^d ≤ μ * d * N^(d-1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero => simp [Nat.sub_sub_self h]
    | succ d =>
      have hf : N^(d+1+1) - (N-μ)^(d+1+1) =
          (N^(d+1) - (N-μ)^(d+1))*(N-μ) + μ*N^(d+1) := by
        have hn : (N-μ)^(d+1) ≤ N^(d+1) :=
          Nat.pow_le_pow_left (Nat.sub_le _ _) _
        have hx := Nat.sub_add_cancel hn
        have hy := Nat.sub_add_cancel h
        rw [pow_succ N (d+1),pow_succ (N-μ) (d+1)]
        apply Nat.sub_eq_of_eq_add
        calc
          _ = (N^(d+1) - (N-μ)^(d+1) + (N-μ)^(d+1))*(N-μ+μ) :=
            by rw [hx,hy]
          _ = _ := by
            rw [mul_add,add_mul,hx]
            ring
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [hf]
      constructor
      · apply le_trans _ (Nat.add_le_add (Nat.mul_le_mul_right _ ih.1)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le N μ) _)))
        rw [pow_succ]
        exact le_of_eq (by ring)
      apply le_trans (Nat.add_le_add_right
        (Nat.mul_le_mul ih.2 (Nat.sub_le _ _)) _)
      rw [pow_succ]
      exact le_of_eq (by ring)

/-- Dyadic part of the upper rank envelope, leaving out the index d. -/
def scale (n j w d : ℕ) := w+j-2+n*(d-1)

theorem scale_eq (hj : 2≤j) :
    4 * (d * 2^scale n j w d) = d * 2^(w+j) * (2^n)^(d-1) := by
  have hh : 4 * 2^(w+j-2) = 2^(w+j) := by
    rw [show 4=(2:ℕ)^2 by decide,← pow_add,show 2+(w+j-2)=w+j by omega]
  rw [scale,pow_add,pow_mul,← hh]
  ring

theorem scale_upper (hj : 2≤j) (hc : 2*c ≤ 2^(w+j)) (ha : c≤2^n)
    (hz : 2*z ≤ (2^n)^d - (2^n-c)^d) :
    z ≤ d * 2^scale n j w d := by
  have hl := hz.trans (loss_bounds ha d).2
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 by decide)
  rw [scale_eq hj]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hc))
  linarith only [hl]

theorem scale_lower (ha : 2^(w+j) ≤ 2^n)
    (hz : c * ((2^n)^d - (2^n-2^(w+j))^d) ≤ 2^(w+j) * (2*z)) :
    c * d * (2^n - 2^(w+j))^(d-1) ≤ 2*z := by
  have hl := (Nat.mul_le_mul_left c (loss_bounds ha d).1).trans hz
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2^(w+j) by positivity)
  convert hl using 1
  ring


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
