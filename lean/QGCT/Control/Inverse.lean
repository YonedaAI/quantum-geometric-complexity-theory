module

public import QGCT.Control.ScaleFactor

/-!
# Recovering the exact first-witness index from a gate budget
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

open Real
variable {s : Bool} {i j d : ℕ}

theorem First.calibration (h : First s i d j) (n : ℕ) :
    Achieves (reading s i d) (cutoff d n) ↔ j ≤ 2*n := by
  have hp : (cutoff d n:ℝ) * base d = 2^(2*n) * (factor d * base d) := by
    rw [cutoff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul,mul_assoc]
    norm_num
  obtain ⟨hl,hu⟩ := factor_bounds d
  constructor
  · intro hh
    have hi := h.lower hh
    rw [hp] at hi
    obtain ⟨a,rfl⟩ := h.index_even
    by_contra! hn
    have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2*n+2 ≤ 2*a)
    rw [pow_add] at he
    have hh' := mul_lt_mul_of_pos_left hu (show (0:ℝ) < 2^(2*n) by positivity)
    linarith
  intro hj
  apply h.upper
  rw [hp,mul_comm (2*π/3)]
  gcongr
  norm_num

theorem calibrated (s : Bool) (i : ℕ) (d n : ℕ) :
    Achieves (reading s i d) (cutoff d n) ↔ Meets (stream s i) (2*n+1) d := by
  have ht := read_interval s i d
  by_cases hb : d ∈ band s i
  · obtain ⟨j,hj⟩ := first_iff.mpr hb
    rw [hj.calibration]
    constructor
    · exact fun h => ⟨j,by omega,hj.heard⟩
    rintro ⟨a,ha,h⟩
    by_contra! hh
    exact h.not_gt (hj.silent a (by omega))
  have hx (j : ℕ) : stream s i j < d := by
    by_contra! he
    rcases he.eq_or_lt with he|he
    · exact hb ⟨word j,he.symm⟩
    obtain ⟨a,_,ha⟩ := earlier he
    exact hb ⟨word a,ha⟩
  have hn : reading s i d = 0 := by
    by_contra hh
    obtain ⟨k,hk⟩ := (Control.finite_iff ht.1 ht.2).mpr (lt_of_le_of_ne ht.1 (Ne.symm hh))
    obtain ⟨m,hm⟩ := exists_nat_gt ((k:ℝ) * envelope d)
    have hy := early_cost s i (fun a (_ : a < m) => hx a) hk
    have hl : (m:ℝ) < 2^m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    exact hm.not_ge (hl.le.trans hy)
  rw [price ht.1 ht.2,hn,arcsin_zero,mul_zero]
  constructor
  · intro h
    linarith [pi_pos]
  rintro ⟨a,_,ha⟩
  exact (ha.not_gt (hx a)).elim

end QGCT.Control
