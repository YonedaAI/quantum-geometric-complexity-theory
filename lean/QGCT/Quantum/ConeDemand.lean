module

public import QGCT.Quantum.ConeFrequency
import Mathlib.Tactic.Linarith

/-!
# Summing a two-way demand over selected wires

A common averaging argument for families of cuts. The set of eligible
slots can be any fixed subset, including a set defined by the real
information carried by their source wires.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib
open QGCT.Quantum.Backbone

namespace QGCT.Quantum.Cone.Demand

variable {m q K : ℕ} {ι : Type*} [DecidableEq ι]
    (B : Finset (Fin (m*m)) → Finset ι) (R : Finset ι)

def Holds : Prop := ∀ (ρ : Perm (Fin m)) (Z : Finset (Fin (m*m))),
  (forward m 0).card ≤ 2*((R ∩ B (pull ρ (controls m) ∪ Z)).card + 1) + Z.card

def count (q : ℕ) (p : ι) :=
  (univ.filter fun x : Trial m q => p ∈ B (queries x)).card

def mean (q : ℕ) (p : ι) : ℝ := (count B q p : ℝ) / Fintype.card (Trial m q)

variable {B R}

lemma total (hm : 20 ≤ m) (hq : 8 ≤ q) (hd : Holds B R) :
    (m*m)*Fintype.card (Trial m q) ≤ 16 * ∑ p ∈ R, count B q p := by
  have h := sum_le_sum (s := univ) (fun x (_ : x ∈ (univ : Finset (Trial m q))) =>
    hd x.1 (red x))
  have hb : (∑ x : Trial m q, (R ∩ B (queries x)).card) = ∑ p ∈ R, count B q p := by
    have he (A : Finset ι) : R ∩ A = R.filter (· ∈ A) := by ext; simp
    simp only [count,he,card_filter]
    rw [sum_comm]
  have hz : (∑ x : Trial m q, (red x).card) =
      ∑ i, (event (Perm (Fin m)) q (n := m*m) i).card := by
    simp only [event,card_filter,mem_filter,mem_univ,true_and,red]
    rw [sum_comm]
  have he : 8 * (∑ x : Trial m q, (red x).card) ≤ (m*m)*Fintype.card (Trial m q) := by
    rw [hz,mul_sum]
    have hle (i : Fin (m*m)) (_ : i ∈ (univ : Finset _)) :
        8 * (event (Perm (Fin m)) q i).card ≤ Fintype.card (Trial m q) := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_left _ hq).trans (event_card i)
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using sum_le_sum hle
  have hf : m*m+8 ≤ 4*(forward m 0).card := by
    have hv := product_gap m 4 5
    have hx : 2*(forward m 0).card = (m-4)*(m-5) := forward_card (k := 0) (by omega)
    have := Nat.mul_le_mul_right m hm
    omega
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← mul_sum,sum_add_distrib,
    sum_const,card_univ,smul_eq_mul,mul_one] at h
  rw [← hb]
  unfold queries
  linarith only [h,he,Nat.mul_le_mul_left (Fintype.card (Trial m q)) hf]

theorem total_mean (hm : 20 ≤ m) (hq : 8 ≤ q) (hd : Holds B R) :
    (m:ℝ)*m ≤ 16 * ∑ p ∈ R, mean B q p := by
  unfold mean
  rw [← sum_div,← mul_div_assoc,le_div_iff₀ (positive m (by omega : 1 ≤ q))]
  exact_mod_cast total hm hq hd

theorem scales (hm : 20 ≤ m) (hd : Holds B R) (cost : ι → ℕ)
    (hs : ∀ p ∈ R, (∑ i ∈ range (K+3), mean B (2^i) p) ≤ cost p) :
    K*(m*m) ≤ 16 * ∑ p ∈ R, cost p := by
  have hl (i : ℕ) (_ : i ∈ range K) :
      (m:ℝ)*m ≤ 16 * ∑ p ∈ R, mean B (2^(3+i)) p := by
    have hq : 8 ≤ 2^(3+i) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right 3 i)
    exact total_mean hm hq hd
  have hsum := sum_le_sum hl
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_comm (s := range K)] at hsum
  have hslot (p : ι) (hp : p ∈ R) :
      (∑ i ∈ range K, mean B (2^(3+i)) p) ≤ cost p := by
    have h := hs p hp
    rw [Nat.add_comm K 3,sum_range_add] at h
    have h₀ : 0 ≤ ∑ i ∈ range 3, mean B (2^i) p := by
      apply sum_nonneg
      intro i _
      unfold mean
      positivity
    linarith only [h,h₀]
  have h' := hsum.trans (mul_le_mul_of_nonneg_left (sum_le_sum hslot) (by norm_num))
  exact_mod_cast h'

end QGCT.Quantum.Cone.Demand
