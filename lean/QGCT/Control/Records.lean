module

public import QGCT.Control.Delay

/-!
# Exact length of a positive comparison record
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison

open Cslib Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform

open QGCT.Torsion

namespace QGCT.Control

open Cslib.Encoding

theorem consume (w : Word) (h : 0 < (dropDelimited w).length) :
    2*(undelimit w).length + 1 + (dropDelimited w).length = w.length := by
  fun_induction undelimit w with
  | case1 b v ih =>
    simp only [dropDelimited_true_cons_cons,List.length_cons] at h ⊢
    have := ih h
    omega
  | case2 w hw =>
    cases w with
    | nil => simp at h
    | cons a r =>
      cases a with
      | false => simp [add_comm]
      | true =>
        cases r with
        | nil => simp at h
        | cons b v => simp at hw

theorem space {w : Word} (h : 0 < time w) :
    2*(left w).length + 2*(right w).length + 2*depth w + 3 + time w = w.length := by
  unfold left right depth time
  unfold time at h
  have h₁ := h.trans_le (Encoding.length_dropDelimited_le _)
  have h₂ := h₁.trans_le (Encoding.length_dropDelimited_le _)
  have := consume _ h
  have := consume _ h₁
  have := consume _ h₂
  omega

theorem code_space (x y : Word) (j t : ℕ) :
    (Comparison.encode x y j t).length = 2*x.length + 2*y.length + 2*j + 3 + t := by
  simp [Comparison.encode,length_delimit]
  omega

variable {s : Bool} {i j d k : ℕ} {w : Word}

theorem reality (h : 0 < level s i w) :
    bit i (false :: w) ≠ bit i (true :: w) ∧
    legal s (left w) (right w) (depth w) (time w) = true ∧
    level s i w = depth w ∧ 0 < time w := by
  by_cases hb : bit i (false :: w) = bit i (true :: w)
  · simp [level,hb] at h
  by_cases hu : legal s (left w) (right w) (depth w) (time w) = true
  · refine ⟨hb,hu,by simp [level,hb,score,hu],?_⟩
    simp [level,hb,score,hu] at h
    have hh := ((legal_iff _ _ _ _ _).mp hu).2 0 h
    change 1 ≤ time w
    simpa [Ladner.clock] using hh.1
  simp [level,hb,score,hu] at h

end QGCT.Control
