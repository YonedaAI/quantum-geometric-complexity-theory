module

public import QGCT.Quantum.SatWeavePressure

/-!
# A cap of order squared length divided by log to the fourth
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

def unitSize (b : ℕ) := 2^b / (8192*b^2)
def cap (b : ℕ) := unitSize b ^ 2

lemma unit_large (h : 64 ≤ b) : b ≤ unitSize b := by
  have hb : 0 < b := by omega
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 8192*b^2)).mpr
  have he : 8192 ≤ 2^(b-b/2) := by
    exact Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 13 ≤ b-b/2)
  calc
    _ = b^3*8192 := by ring
    _ ≤ b^3*2^(b-b/2) := Nat.mul_le_mul_left _ he
    _ ≤ _ := half_saving h le_rfl

lemma cap_large (h : 64 ≤ b) : b^2 ≤ cap b := Nat.pow_le_pow_left (unit_large h) 2

lemma cap_pos (h : 64 ≤ b) : 1 ≤ cap b :=
  (show 1 ≤ b^2 by nlinarith).trans (cap_large h)

lemma cap_width (h : 64 ≤ b) : Width b (2^b/b) (cap b) := by
  have hu := unit_large h
  have hs : Nat.sqrt (2*cap b)+1 ≤ 3*unitSize b := by
    have he : Nat.sqrt (2*cap b) ≤ 2*unitSize b :=
      (Nat.sqrt_le_sqrt (by unfold cap;nlinarith : 2*cap b ≤ (2*unitSize b)^2)).trans_eq
        (Nat.sqrt_eq' _)
    omega
  apply (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr
  calc
    _ ≤ 1280*(3*unitSize b)*(2*b)*b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) (by omega))
    _ = 7680*b^2*unitSize b := by ring
    _ ≤ 8192*b^2*unitSize b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ ≤ _ := Nat.mul_div_le _ _

lemma unit_bound (h : 64 ≤ b) : 2^b ≤ 16384*b^2*unitSize b := by
  have hu := unit_large h
  have hb : 0 < b := by omega
  have he : 2^b < (unitSize b + 1)*(8192*b^2) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_add_one _)
  exact he.le.trans ((Nat.mul_le_mul_right _ (show unitSize b+1 ≤ 2*unitSize b by omega))
    |>.trans_eq (by ring))

def priceFactor := (13000*16384)^2

lemma cap_bound (h : 64 ≤ b) (hl : 2^b ≤ L) (hu : L ≤ 13000*2^b) :
    L^2 ≤ priceFactor * (Nat.log 2 L)^4 * cap b := by
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hl
  calc
    _ ≤ (13000*(16384*b^2*unitSize b))^2 :=
      Nat.pow_le_pow_left (hu.trans (Nat.mul_le_mul_left _ (unit_bound h))) 2
    _ = priceFactor * b^4 * cap b := by unfold priceFactor cap;ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))

lemma cubic_bound (h : 64 ≤ b) (hl : 2^b ≤ L) (hu : L ≤ 13000*2^b) :
    L^3 ≤ 13000 * priceFactor * (Nat.log 2 L)^4 * (cap b * 2^b) := by
  rw [show L^3 = L^2*L by ring]
  exact (Nat.mul_le_mul (cap_bound h hl hu) hu).trans_eq (by ring)

end QGCT.Quantum.SatWeave
