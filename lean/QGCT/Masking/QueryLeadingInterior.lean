module

public import QGCT.Masking.QueryLeadingComparison

/-!
# A logarithmic margin at both ends of the budget range

Taking p and r large compared with log₂(n) permits both the sparse
and partial interpolation proofs to work uniformly. Only the extra
projection width depends sensitively on p/r.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Leading

variable {K D p r s q : ℕ}

def width (n : ℕ) := Nat.clog 2 (8*(n+1))

def buffer (p r : ℕ) := Nat.clog 2 (4*p/r+1)

theorem width_pos (n : ℕ) : 0 < width n := Nat.clog_pos (by decide) (by omega)

theorem width_le (n : ℕ) : 8*(n+1) ≤ 2^width n := Nat.le_pow_clog (by decide) _

theorem buffer_le (p r : ℕ) : buffer p r ≤ width (p+r) := by
  apply Nat.clog_le_of_le_pow
  have := Nat.div_le_self (4*p) r
  exact le_trans (by omega) (width_le _)

theorem buffer_lower (hr : 0 < r) : 4*p ≤ r*2^buffer p r :=
  (Nat.lt_mul_div_succ _ hr).le.trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _))

theorem buffer_upper (p r : ℕ) : r*2^buffer p r ≤ 8*p+r := by
  by_cases h : 1 < 4*p/r+1
  · have hn := Nat.pow_pred_clog_lt_self 2 h
    have hc := Nat.clog_pos (by decide : 1 < 2) h
    have hh : 2^buffer p r ≤ (4*p/r)*2 := by
      unfold buffer
      rw [← Nat.succ_pred_eq_of_pos hc,pow_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    linarith only [Nat.mul_le_mul_left r hh,Nat.div_mul_le_self (4*p) r,Nat.zero_le r]
  have : 4*p/r = 0 := Nat.eq_zero_of_le_zero (by omega)
  simp [buffer,this]

structure Interior (K p r s : ℕ) : Prop where
  pos : 0 < K
  first : K*width (p+r) ≤ p
  last : K*width (p+r) ≤ r
  lower : 2^p ≤ s
  upper : s < 2^(p+1)

theorem Interior.mono (h : Interior K p r s) (hd : 0 < D) (hd' : D ≤ K) :
    Interior D p r s :=
  ⟨hd,(Nat.mul_le_mul_right _ hd').trans h.first,
    (Nat.mul_le_mul_right _ hd').trans h.last,h.lower,h.upper⟩

theorem Interior.kp (h : Interior K p r s) : K ≤ p :=
  (Nat.le_mul_of_pos_right _ (width_pos _)).trans h.first

theorem Interior.kr (h : Interior K p r s) : K ≤ r :=
  (Nat.le_mul_of_pos_right _ (width_pos _)).trans h.last

theorem Interior.wp (h : Interior K p r s) : width (p+r) ≤ p :=
  (Nat.le_mul_of_pos_left _ h.pos).trans h.first

theorem Interior.wr (h : Interior K p r s) : width (p+r) ≤ r :=
  (Nat.le_mul_of_pos_left _ h.pos).trans h.last

theorem Interior.band (h : Interior K p r s) : Band (p+r) p r s :=
  ⟨h.pos.trans_le h.kp,(Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right _ (h.pos.trans_le h.kr)),
    (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (h.pos.trans_le h.kp)),h.lower,h.upper⟩

theorem Interior.size (h : Interior K p r s) : 8*(p+r+1) ≤ s :=
  (width_le _).trans ((Nat.pow_le_pow_right (by decide) h.wp).trans h.lower)

theorem Interior.free (h : Interior K p r s) (hk : 4 ≤ K) : 2*(p+15) ≤ 2^r := by
  have := hk.trans h.kp
  exact le_trans (by omega) ((width_le _).trans (Nat.pow_le_pow_right (by decide) h.wr))

end Coherent.Leading

end QGCT.Masking
