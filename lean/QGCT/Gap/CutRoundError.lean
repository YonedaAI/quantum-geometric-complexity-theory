module

public import QGCT.Gap.CutBoost
public import Mathlib.Data.Nat.Dist

/-!
# The finite width of the rounding error

For batch size N the ideal piecewise linear premium is exact
outside a strip of width proportional to N. A triangular number
bounds the pointwise error throughout the strip.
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

def tri : ℕ → ℕ
  | 0 => 0
  | j+1 => tri j + (j+1)

theorem tri_mono : Monotone tri := monotone_nat_of_le_succ <| fun j => by rw [tri]; omega

theorem tri_twice (a : ℕ) : 2*tri a = a*(a+1) := by
  induction a with
  | zero => simp [tri]
  | succ a ih =>
    rw [tri,Nat.mul_add,ih]
    ring

def strip (d n t : ℕ) := tri (d/2 - Nat.dist n (2*t))

theorem strip_zero (h : d/2 ≤ Nat.dist n (2*t)) : strip d n t = 0 := by
  rw [strip,Nat.sub_eq_zero_of_le h,tri]

theorem strip_le (d n t : ℕ) : strip d n t ≤ tri (d/2) :=
  tri_mono (Nat.sub_le _ _)

theorem tri_step (a j : ℕ) :
    tri (a-j) + tri (a-(j+2)) ≤ 2*tri (a-(j+1))+1 := by
  by_cases h : j+2 ≤ a
  · rw [show a-j = (a-(j+2))+1+1 by omega,show a-(j+1) = (a-(j+2))+1 by omega]
    rw [tri,tri]
    omega
  have h' := tri_mono (show a-j ≤ 1 by omega)
  rw [show a-(j+2) = 0 by omega,show a-(j+1) = 0 by omega]
  exact by simpa [tri] using h'

theorem strip_step (d n t : ℕ) :
    strip d n (t+1) + strip d n t + (if n = 2*t+1 then d else 0) ≤
      2*strip d (n+1) (t+1)+1 := by
  unfold strip Nat.dist
  rcases lt_trichotomy n (2*t+1) with h|h|h
  · rw [ite_eq_right h.ne]
    have he := tri_step (d/2) (2*t-n)
    rw [show n-2*(t+1)+(2*(t+1)-n) = 2*t-n+2 by omega,
        show n-2*t+(2*t-n) = 2*t-n by omega,
        show n+1-2*(t+1)+(2*(t+1)-(n+1)) = 2*t-n+1 by omega,add_comm _ (tri _),add_zero]
    exact he
  · rw [ite_eq_left h]
    rw [show n-2*(t+1)+(2*(t+1)-n) = 1 by omega,
        show n-2*t+(2*t-n) = 1 by omega,
        show n+1-2*(t+1)+(2*(t+1)-(n+1)) = 0 by omega,Nat.sub_zero]
    have hh : tri (d/2) = tri (d/2-1)+d/2 := by
      cases hd : d/2 <;> simp [tri]
    omega
  rw [ite_eq_right h.ne']
  have he := tri_step (d/2) (n-2*(t+1))
  rw [show n-2*(t+1)+(2*(t+1)-n) = n-2*(t+1) by omega,
      show n-2*t+(2*t-n) = n-2*(t+1)+2 by omega,
      show n+1-2*(t+1)+(2*(t+1)-(n+1)) = n-2*(t+1)+1 by omega,add_zero]
  exact he

end QGCT.Gap.Slices.Cut.Cover
