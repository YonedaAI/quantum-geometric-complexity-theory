module

public import QGCT.Quantum.SatMomentPrice

/-!
# Adding the charges on a doubly exponential sequence of thresholds
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatMoment

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched SatConditional SatTrail SatContrast
open scoped Classical BigOperators

variable {n L d a b i j k m s t M : ℕ} {C : Circuit signature L 1}
    {e : BitString n → BitString L} {P : Finset (Pins C)}

def level (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (2*a*level a i)^2

lemma level_pos (ha : 0 < a) (k : ℕ) : 1 ≤ level a k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [level]
    exact one_le_pow₀ (Nat.mul_pos (by omega) ih)

lemma caps (ha : 0 < a) (k : ℕ) :
    (∑ i ∈ range k, a * level a i) ≤ Nat.sqrt (level a k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hx := (ih.trans (Nat.sqrt_le_self _)).trans (Nat.le_mul_of_pos_left _ ha)
    rw [sum_range_succ,Nat.le_sqrt',level]
    exact Nat.pow_le_pow_left (by linarith only [hx]) _

lemma caps_last (ha : 0 < a) (k : ℕ) :
    (∑ i ∈ range (k+1), a * level a i) ≤ 2*a*level a k := by
  have h := ((caps ha k).trans (Nat.sqrt_le_self _)).trans (Nat.le_mul_of_pos_left _ ha)
  rw [sum_range_succ]
  linarith only [h]

/-- Only the highest participating scale can charge the full square
root. All earlier caps together cost at most one more square root. -/
lemma cumulative (ha : 0 < a) (k m : ℕ) :
    (∑ i ∈ range k, fee a (level a i) m) ≤ 5 * Nat.sqrt m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    by_cases h : level a k < m
    · have hx := (sum_le_sum (s:=range k) fun i _ => fee_le a (level a i) m).trans
        ((caps ha k).trans (Nat.sqrt_le_sqrt h.le))
      linarith only [hx,fee_root a (level a k) m]
    rw [fee,ite_eq_right h,add_zero]
    exact ih

def roots (C : Circuit signature L 1) (e : BitString n → BitString L)
    (P : Finset (Pins C)) :=
  ∑ w ∈ signals C \ P, Nat.sqrt (least C e w univ)

theorem combined (hp : Projection e) (hd : (d:ℝ) ≤ drift (response C e))
    (hs : 2*C.size+1 ≤ a*d) (k : ℕ) (P : Finset (Pins C)) :
    (k+1)*d ≤ (P.card+1)*(2*a*level a k) + 5*roots C e P := by
  have ha := positive hs
  have hx := sum_le_sum (s:=range (k+1)) fun i _ => single hp hd hs (level_pos ha i) P
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,← mul_sum,sum_comm] at hx
  refine hx.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (caps_last ha k)) ?_)
  rw [roots,mul_sum]
  exact sum_le_sum fun w _ => cumulative ha _ _

theorem many (hp : Projection e) (hd : (d:ℝ) ≤ drift (response C e))
    (hs : 2*C.size+1 ≤ a*d) (he : (P.card+1)*(2*a*level a k) ≤ d) :
    k*d ≤ 5*roots C e P := by
  linarith only [combined hp hd hs k P,he]

def tiers (n : ℕ) := Nat.log 2 (Nat.log 2 n)

lemma tiers_lower (hn : 2 ≤ n) : 2^(2^tiers n) ≤ n := by
  have hh := Nat.pow_log_le_self 2 (Nat.log_pos (by norm_num : 1 < 2) hn).ne'
  exact (Nat.pow_le_pow_right (by norm_num) hh).trans (Nat.pow_log_le_self 2 (by omega))

lemma tiers_upper (n : ℕ) : n < 2^(2^(tiers n + 1)) := by
  have hh : Nat.log 2 n < 2^(tiers n + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).trans_le
    (Nat.pow_le_pow_right (by norm_num) hh)

lemma scale_le (hu : (b+1)*(2*a)^2 ≤ 2^(2^s)) (k : ℕ) :
    (b+1)*(2*a)^2 * level a k ≤ 2^(2^(s+k)) := by
  induction k with
  | zero => simpa [level] using hu
  | succ k ih =>
    have hh := Nat.pow_le_pow_left ih 2
    rw [level,← Nat.add_assoc s k 1,pow_succ 2 (s+k),pow_mul]
    refine le_trans ?_ hh
    have hx := Nat.le_mul_of_pos_left
      ((b+1)*(2*a)^2*(2*a*level a k)^2) (Nat.succ_pos b)
    exact hx.trans_eq (by rw [Nat.succ_eq_add_one]; ring)

/-- The base scale and one extra unit for each full level surviving
the gate and deletion budgets. -/
def span (n r D : ℕ) := 1 + (tiers (n/(D+1)) - tiers r)

lemma ratio_tiers (r : ℕ) : (2*(49*r))^2 ≤ 2^(2^(tiers r + 5)) := by
  let t := 2^(tiers r + 1)
  have ht : 1 ≤ t := by unfold t;exact one_le_pow₀ (by norm_num)
  have he : 2^(tiers r + 5) = t*16 := by
    unfold t
    rw [show tiers r + 5 = (tiers r + 1) + 4 by omega,pow_add];rfl
  have hu : 2*(49*r) ≤ 2^(7+t) := by
    rw [pow_add]
    have hh : r < 2^t := tiers_upper r
    norm_num
    omega
  refine (Nat.pow_le_pow_left hu 2).trans ?_
  rw [← pow_mul,he]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma active_scales (hD : P.card ≤ D) (hn : 196*r*(D+1) ≤ n) (hr : 0 < r)
    (hk : tiers (n/(D+1)) = tiers r + 5 + k) :
    (P.card+1)*(2*(49*r)*level (49*r) k) ≤ n := by
  have hh := scale_le (b:=0) (s:=tiers r + 5) (a:=49*r)
    (by simpa using ratio_tiers r) k
  rw [zero_add,one_mul,← hk] at hh
  have hu := (Nat.le_div_iff_mul_le (Nat.succ_pos D)).mpr hn
  have ht : 2 ≤ n/(D+1) := (by omega : 2 ≤ 196*r).trans hu
  have hx := hh.trans (tiers_lower ht)
  have hv := (Nat.le_div_iff_mul_le (Nat.succ_pos D)).mp hx
  rw [mul_comm (P.card+1)]
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _
    (Nat.le_self_pow (by decide : 2 ≠ 0) _)) (Nat.add_le_add_right hD _)) hv




end QGCT.Quantum.SatMoment
