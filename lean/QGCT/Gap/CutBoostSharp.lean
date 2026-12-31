module

public import QGCT.Gap.CutRoundError

/-!
# A sharp bound for the integral premium outside the central strip
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Branch

variable {n m b c : ℕ} {ρ : BitString m → BitString n} {r s : ℝ}
  {f : BooleanFunction n} {u : BooleanFunction m} {i : Fin n}

variable {N d t : ℕ}

theorem ideal_step (d n t : ℕ) :
    2*(d*min (n+1) (2*(t+1))) = d*min n (2*(t+1)) + d*min n (2*t) + 2*d +
      (if n = 2*t+1 then d else 0) := by
  have hh := congrArg (d * ·)
    (show 2*min (n+1) (2*(t+1)) = min n (2*(t+1))+min n (2*t)+2+
      (if n = 2*t+1 then 1 else 0) by split <;> omega)
  rw [Nat.mul_left_comm d 2,Nat.mul_add d,Nat.mul_add d,Nat.mul_add d,Nat.mul_comm d 2] at hh
  simpa only [mul_ite,mul_one,mul_zero] using hh

theorem even_strip (d n t : ℕ) :
    d*min n (2*t) ≤ boost (2*d) n t + strip d n t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    cases t with
    | zero => simp
    | succ t =>
      have h₁ := ih (t+1)
      have h₂ := ih t
      have h₃ := strip_step d n t
      have h₄ := ideal_step d n t
      rw [boost]
      omega

theorem boost_sharp (N n t : ℕ) :
    (N/2)*min n (2*t)+(N%2)*min n t ≤ boost N n t + strip (N/2) n t := by
  rw [boost_split]
  have h := even_strip (N/2) n t
  omega

theorem boost_exact (h : N/4 ≤ Nat.dist n (2*t)) :
    boost N n t = (N/2)*min n (2*t)+(N%2)*min n t := by
  have hh := boost_sharp N n t
  rw [strip_zero (by omega : N/2/2 ≤ Nat.dist n (2*t)),add_zero] at hh
  exact le_antisymm (boost_le N n t) hh

end QGCT.Gap.Slices.Cut.Cover
