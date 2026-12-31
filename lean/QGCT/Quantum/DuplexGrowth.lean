module

public import QGCT.Quantum.DuplexFrequency
import Mathlib.Tactic.Linarith

/-!
# Directed Hamiltonicity needs many increases of the smaller support

Unbounded local growth and reuse are permitted. Only the ratio of the
smaller argument sizes at consecutive gates is charged. A long chain
reading a raw bit at each step has no such growth.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics

namespace QGCT.Quantum.Cone.Duplex

variable {m K : ℕ} (C : Circuit signature (m*m) 1)

theorem charge_scales (hm : 4 < m) {d : ℕ} (hk : 2^K ≤ m) (p : C.Slot)
    (hd : side C (.gate p.1) ≤ side C (C.slotWire p) * 2^d) :
    ∑ i ∈ range K, charge C (2^i) p ≤ d+10 := by
  let A := side C (C.slotWire p)
  let B := side C (.gate p.1)
  let f : ℕ → ℝ
    | 0 => 0
    | i+1 => if i < K then charge C (2^i) p else 0
  have hq0 (i : ℕ) : 1 ≤ 2^i := Nat.succ_le_of_lt (by positivity)
  have ha : 0 < A := positive_side C _
  have hb : B*2 ≤ A * 2^(d+1) := by
    rw [pow_succ,← mul_assoc]
    exact Nat.mul_le_mul_right _ hd
  have h0 (i) : 0 ≤ f i := by
    cases i with
    | zero => exact le_rfl
    | succ j =>
      change 0 ≤ if j < K then charge C (2^j) p else 0
      split
      · exact charge_nonneg _ _ _
      · exact le_rfl
  have h1 (i) : f i ≤ 1 := by
    cases i with
    | zero => exact zero_le_one
    | succ j =>
      change (if j < K then charge C (2^j) p else 0) ≤ 1
      split
      · exact charge_unit _ (hq0 j) _
      · exact zero_le_one
  have hs (i) : f i * A ≤ 2^i := by
    cases i with
    | zero => simp [f]
    | succ j =>
      rw [show f (j+1) = (if j < K then charge C (2^j) p else 0) from rfl,pow_succ']
      split
      · simpa using charge_source C (hq0 j) p
      · simp
  have ht (i) : f i * 2^i ≤ 25*((B*2:ℕ):ℝ) := by
    cases i with
    | zero => simp [f]
    | succ j =>
      rw [show f (j+1) = (if j < K then charge C (2^j) p else 0) from rfl,pow_succ]
      split
      · rename_i hi
        have hq := (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le).trans hk
        have he : charge C (2^j) p * 2^j ≤ 25*B := by
          simpa using charge_target C hm (hq0 j) hq p
        push_cast
        linarith only [he]
      · simp
  have ht' := dyadic ha hb f h0 h1 hs ht (K+1)
  have he : (∑ i ∈ range K, charge C (2^i) p) = ∑ i ∈ range K, f (i+1) :=
    sum_congr rfl fun _ hi => (ite_eq_left (mem_range.mp hi)).symm
  rw [sum_range_succ',show f 0 = 0 from rfl,add_zero] at ht'
  rw [he]
  push_cast at ht'
  linarith only [ht']

variable {C : Circuit signature (m*m) 1}

theorem multiscale (hm : 20 ≤ m) (hk : 2^(K+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (d : C.Slot → ℕ) (hd : Regular C d) :
    K*(m*m) ≤ 16 * ∑ p, (d p + 10) := by
  have hl (i : ℕ) (_ : i ∈ range K) :
      (m:ℝ)*m ≤ 16 * ∑ p, charge C (2^(3+i)) p := by
    have hq : 8 ≤ 2^(3+i) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right 3 i)
    exact total_charge hm hq hc
  have hsum := sum_le_sum hl
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_comm (s := range K)] at hsum
  have hslot (p : C.Slot) (_ : p ∈ (univ : Finset _)) :
      (∑ i ∈ range K, charge C (2^(3+i)) p) ≤ (d p:ℝ)+10 := by
    have h := charge_scales C (by omega) hk p (hd p)
    rw [Nat.add_comm K 3,sum_range_add] at h
    have h₀ := sum_nonneg (s := range 3) (fun i _ => charge_nonneg C (2^i) p)
    linarith only [h,h₀]
  have h' := hsum.trans (mul_le_mul_of_nonneg_left (sum_le_sum hslot) (by norm_num))
  exact_mod_cast h'

theorem growth_cost (hm : 20 ≤ m) (hk : 2^(K+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (d : C.Slot → ℕ) (hd : Regular C d) :
    K*(m*m) ≤ 320*C.size + 16 * ∑ p, d p := by
  have h := multiscale hm hk hc d hd
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at h
  have := slots_le C
  omega

/-- The smaller argument support can stay bounded even when
the full gate support grows arbitrarily. -/
theorem bounded_growth (hm : 20 ≤ m) (hk : 2^(K+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    {d : ℕ} (hd : Regular C (fun _ => d)) :
    K*(m*m) ≤ 32*(d+10)*C.size := by
  have h := multiscale hm hk hc _ hd
  rw [sum_const,card_univ,smul_eq_mul] at h
  linarith only [h,Nat.mul_le_mul_right (d+10) (slots_le C)]

/-- Any prescribed linear coefficient is eventually exceeded for
circuits with bounded growth of the smaller argument. -/
theorem unbounded_ratio (d r : ℕ) (hm : 2^(32*(d+10)*(r+1)+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hd : Regular C (fun _ => d)) :
    r*(m*m) < C.size := by
  have h₁ : 5 ≤ 32*(d+10)*(r+1)+3 := by
    have := Nat.mul_le_mul (show 10 ≤ d+10 by omega) (show 1 ≤ r+1 by omega)
    linarith only [this]
  have hm' : 20 ≤ m := (le_trans (by decide : 20 ≤ 2^5) (Nat.pow_le_pow_right (by decide) h₁)).trans hm
  have h := bounded_growth hm' hm hc hd
  rw [Nat.mul_assoc (32*(d+10))] at h
  have h' := Nat.le_of_mul_le_mul_left h (show 0 < 32*(d+10) by omega)
  have hm₀ : 0 < m := by omega
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hm₀ hm₀)).trans_le h'

end QGCT.Quantum.Cone.Duplex
