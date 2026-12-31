module

public import QGCT.Control.Leakage

/-!
# A lower bound on the number of charged reflections
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

open Real

def act (t : ℝ) : Bool → Spin
  | false => tick
  | true => reflect t

def run (t : ℝ) (w : List Bool) : Spin := (w.map (act t)).prod

def Achieves (t : ℝ) (k : ℕ) : Prop := ∃ w : List Bool, w.count true ≤ k ∧ Mixed (run t w)

variable {A : Spin} {a t : ℝ} {k : ℕ}

theorem cons (t : ℝ) (b : Bool) (w : List Bool) :
    run t (b :: w) = act t b * run t w := by simp [run]

theorem run_unitary (h : |t| ≤ 1) (w : List Bool) : (run t w)ᴴ * run t w = 1 := by
  induction w with
  | nil => simp [run]
  | cons b w ih =>
    rw [cons]
    cases b
    · exact combine tick_unitary ih
    exact combine (reflect_unitary h) ih

theorem angle_limit (ht : 0 ≤ t) (hu : t ≤ 1) (w : List Bool)
    (hb : w.count true * arcsin t ≤ π/2) : Near (run t w) (w.count true * arcsin t) := by
  have hd := arcsin_nonneg.mpr ht
  induction w with
  | nil => right; simp [run]
  | cons b w ih =>
    rw [cons]
    cases b
    · simp [act] at hb ⊢
      exact (ih hb).turn
    simp only [List.count_cons,beq_self_eq_true,ite_true,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,act] at hb ⊢
    exact (ih (by linarith)).advance
      (run_unitary (by rwa [abs_of_nonneg ht]) w) (by positivity) ht hu hb

theorem Near.not_mixed (h : Near A a) (ha : 0 ≤ a) (hd : a < π/6) : ¬ Mixed A := by
  have hs := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) hd
  rw [sin_pi_div_six] at hs
  exact fun hm => h.elim (fun e => hs.not_ge (hm.1.trans e)) (fun e => hs.not_ge (hm.2.trans e))

theorem speed_limit (ht : 0 ≤ t) (hu : t ≤ 1) (h : Achieves t k) :
    π/6 ≤ k * arcsin t := by
  obtain ⟨w,hw,hm⟩ := h
  have hd := arcsin_nonneg.mpr ht
  by_contra! hn
  have hh := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) hd).trans_lt hn
  exact (angle_limit ht hu w (by linarith [pi_pos])).not_mixed (by positivity) hh hm

end QGCT.Control
