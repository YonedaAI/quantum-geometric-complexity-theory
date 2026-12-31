module

public import QGCT.Quantum.DominatorMass
import Mathlib.Tactic.Linarith

/-!
# A multiscale theorem permitting arbitrary reconvergence

The scale of a wire is its smallest residual support after deletion
of at most one proper earlier wire. A circuit can repeatedly broadcast
and recombine an arbitrarily large shared cone without increasing this
scale, provided few fresh coordinates enter outside that cone.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Cone.Demand

namespace QGCT.Quantum.Cone.Dominator

variable {m K d : ℕ} (C : Circuit signature (m*m) 1)

lemma mean_unit {q : ℕ} (hq : 1 ≤ q) (p : C.Slot) : mean (crossing C) q p ≤ 1 := by
  rw [mean,div_le_iff₀ (positive m hq),one_mul]
  unfold count
  exact_mod_cast card_le_univ _

lemma mean_nonneg (q : ℕ) (p : C.Slot) : 0 ≤ mean (crossing C) q p := by
  unfold mean
  positivity

theorem charge_scales (hm : 4 < m) (hk : 2^K ≤ m) (p : C.Slot)
    (hd : width C (.gate p.1) ≤ width C (C.slotWire p)*2^d) :
    ∑ i ∈ range K, mean (crossing C) (2^i) p ≤ d+12 := by
  let A := width C (C.slotWire p)
  let B := width C (.gate p.1)
  let f (i : ℕ) := if 3 ≤ i ∧ i < 3+K then mean (crossing C) (2^(i-3)) p else 0
  have hq0 (i : ℕ) : 1 ≤ 2^i := Nat.succ_le_of_lt (by positivity)
  have ha : 0 < A := positive_width C _
  have hb : B*8 ≤ A * 2^(d+3) := by
    rw [pow_add,← mul_assoc]
    exact Nat.mul_le_mul_right _ hd
  have h0 (i) : 0 ≤ f i := by
    unfold f
    split
    · exact mean_nonneg _ _ _
    · exact le_rfl
  have h1 (i) : f i ≤ 1 := by
    unfold f
    split
    · exact mean_unit _ (hq0 _) _
    · exact zero_le_one
  have he (i) (hi : 3 ≤ i) : (2:ℝ)^i = 8*2^(i-3) := by
    rw [show (8:ℝ) = 2^3 by norm_num,← pow_add,Nat.add_sub_of_le hi]
  have hs (i) : f i * A ≤ 2^i := by
    unfold f
    split
    · rename_i hi
      rw [he i hi.1]
      simpa using source C (hq0 (i-3)) p
    · simp
  have ht (i) : f i * 2^i ≤ 25*((B*8:ℕ):ℝ) := by
    unfold f
    split
    · rename_i hi
      have hq := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show i-3 ≤ K by omega)).trans hk
      have h : mean (crossing C) (2^(i-3)) p * 2^(i-3) ≤ 25*B := by
        simpa using target C hm (hq0 (i-3)) hq p
      rw [he i hi.1]
      push_cast
      linarith only [h]
    · simp
  have hu := dyadic ha hb f h0 h1 hs ht (3+K)
  have hv : (∑ i ∈ range K, mean (crossing C) (2^i) p) = ∑ i ∈ range K, f (3+i) := by
    apply sum_congr rfl
    intro i hi
    simp [f,mem_range.mp hi]
  rw [sum_range_add] at hu
  rw [hv]
  push_cast at hu
  linarith only [hu,sum_nonneg (s := range 3) (fun i _ => h0 i)]

variable {C : Circuit signature (m*m) 1}

/-- Arbitrary circuits must exhibit many large jumps of support
remaining outside a single earlier bottleneck, or use many gates. -/
theorem multiscale (hm : 20 ≤ m) (hk : 2^(K+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (e : C.Slot → ℕ) (he : ∀ p ∈ Duplex.eligible (split C),
      width C (.gate p.1) ≤ width C (C.slotWire p)*2^(e p)) :
    K*(m*m) ≤ 16 * ∑ p ∈ Duplex.eligible (split C), (e p + 12) := by
  apply Demand.scales hm (Duplex.information_demand (split C) (unary C) (by omega) hc)
  intro p hp
  push_cast
  exact charge_scales C (by omega) hk p (he p hp)

theorem bounded_growth (hm : 20 ≤ m) (hk : 2^(K+3) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hd : ∀ p ∈ Duplex.eligible (split C),
      width C (.gate p.1) ≤ width C (C.slotWire p)*2^d) :
    K*(m*m) ≤ 32*(d+12)*C.size := by
  have h := multiscale hm hk hc (fun _ => d) hd
  rw [sum_const,smul_eq_mul] at h
  have hs := (card_le_univ (Duplex.eligible (split C))).trans (slots_le C)
  linarith only [h,Nat.mul_le_mul_right (d+12) hs]

end QGCT.Quantum.Cone.Dominator
