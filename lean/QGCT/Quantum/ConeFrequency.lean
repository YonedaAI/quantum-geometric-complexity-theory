module

public import QGCT.Quantum.ConeControls
import Mathlib.Tactic.Linarith

/-!
# A simultaneous demand at every dilution scale

Each input is marked with frequency 1/q in addition to the random
selector coordinates. Every scale forces a large expected boundary.
For any argument slot, its chance of crossing is bounded in terms of
the supports immediately before and after that slot.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Backbone

namespace QGCT.Quantum.Cone

variable {m q : ℕ} (C : Circuit signature (m*m) 1)

def trials (q : ℕ) (p : C.Slot) :=
  univ.filter fun x : Trial m q => p ∈ boundary C (queries x)

def charge (q : ℕ) (p : C.Slot) : ℝ :=
  ((trials C q p).card : ℝ) / Fintype.card (Trial m q)

lemma positive (m : ℕ) (hq : 1 ≤ q) : 0 < (Fintype.card (Trial m q) : ℝ) := by
  let _ : NeZero q := ⟨by omega⟩
  exact_mod_cast Fintype.card_pos

lemma charge_unit (hq : 1 ≤ q) (p : C.Slot) : charge C q p ≤ 1 := by
  rw [charge,div_le_iff₀ (positive m hq),one_mul]
  exact_mod_cast card_le_univ _

lemma charge_nonneg (q : ℕ) (p : C.Slot) : 0 ≤ charge C q p := by
  unfold charge
  positivity

lemma charge_source (hq : 1 ≤ q) (p : C.Slot) :
    charge C q p * span C (C.slotWire p) ≤ q := by
  let A := inputs C (C.slotWire p)
  have hs : trials C q p ⊆ avoids (Perm (Fin m)) q A := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,disjoint_of_subset_right subset_union_right
      (mem_filter.mp (mem_filter.mp hx).2).2.1⟩
  have ht := (Nat.mul_le_mul_right A.card (card_le_card hs)).trans (avoids_card hq A)
  have hu : (trials C q p).card * span C (C.slotWire p) ≤ q * Fintype.card (Trial m q) := by
    rw [Nat.mul_comm q,span]
    rcases le_total A.card 1 with h | h
    · rw [max_eq_left h,mul_one]
      exact (card_le_univ _).trans (Nat.le_mul_of_pos_right _ hq)
    · rw [max_eq_right h]
      exact ht
  rw [charge,div_mul_eq_mul_div,div_le_iff₀ (positive m hq)]
  exact_mod_cast hu

lemma charge_target (hm : 4 < m) (hq : 1 ≤ q) (hq' : q ≤ m) (p : C.Slot) :
    charge C q p * q ≤ 25 * span C (.gate p.1) := by
  let B := inputs C (.gate p.1)
  have hs : trials C q p ⊆ univ.filter fun x : Trial m q => ¬Disjoint B (queries x) :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hx).2).2.2⟩
  have ht := (Nat.mul_le_mul_right q (card_le_card hs)).trans (hits_card hm hq' B)
  have hu : (trials C q p).card * q ≤ 25 * span C (.gate p.1) * Fintype.card (Trial m q) := by
    rw [Nat.mul_comm _ (Fintype.card _)]
    exact ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_right _ _)))
  rw [charge,div_mul_eq_mul_div,div_le_iff₀ (positive m hq)]
  exact_mod_cast hu

variable {C : Circuit signature (m*m) 1}

lemma total_trials (hm : 20 ≤ m) (hq : 8 ≤ q)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (m*m)*Fintype.card (Trial m q) ≤ 8 * ∑ p, (trials C q p).card := by
  have h := sum_le_sum (s := univ) (fun x (_ : x ∈ (univ : Finset (Trial m q))) =>
    hamiltonian_boundary (by omega) hc x.1 (red x))
  have hb : (∑ x : Trial m q, (boundary C (queries x)).card) =
      ∑ p, (trials C q p).card := by
    simp only [trials,card_filter,mem_filter,mem_univ,true_and,boundary]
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
  have hf : m*m+4 ≤ 4*(forward m 0).card := by
    have hv := product_gap m 4 5
    have hx : 2*(forward m 0).card = (m-4)*(m-5) := forward_card (k := 0) (by omega)
    have := Nat.mul_le_mul_right m hm
    omega
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,sum_add_distrib,
    sum_const,card_univ,smul_eq_mul,mul_one] at h
  rw [← hb]
  unfold queries
  linarith only [h,he,Nat.mul_le_mul_left (Fintype.card (Trial m q)) hf]

theorem total_charge (hm : 20 ≤ m) (hq : 8 ≤ q)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (m:ℝ)*m ≤ 8 * ∑ p, charge C q p := by
  unfold charge
  rw [← sum_div,← mul_div_assoc,le_div_iff₀ (positive m (by omega : 1 ≤ q))]
  exact_mod_cast total_trials hm hq hc

end QGCT.Quantum.Cone
