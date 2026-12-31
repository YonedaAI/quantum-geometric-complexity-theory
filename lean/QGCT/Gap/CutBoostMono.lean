module

public import QGCT.Gap.CutAdaptive

/-!
# Monotonicity of the integral premium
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

theorem boost_more (N n t : ℕ) : boost N n t ≤ boost N (n+1) t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    cases t with
    | zero => simp
    | succ t =>
      have h₁ := ih t
      have h₂ := ih (t+1)
      rw [boost,boost]
      omega

theorem boost_allow (N n t : ℕ) : boost N n t ≤ boost N n (t+1) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    cases t with
    | zero => simp
    | succ t =>
      have h₁ := ih t
      have h₂ := ih (t+1)
      rw [boost,boost]
      omega

theorem boost_mono (N : ℕ) (hn : n ≤ m) (ht : t ≤ b) : boost N n t ≤ boost N m b := by
  have hx : Monotone (fun j => boost N j t) := monotone_nat_of_le_succ (fun j => boost_more N j t)
  have hy : Monotone (boost N m) := monotone_nat_of_le_succ (fun j => boost_allow N m j)
  exact (hx hn).trans (hy ht)

end QGCT.Gap.Slices.Cut.Cover
