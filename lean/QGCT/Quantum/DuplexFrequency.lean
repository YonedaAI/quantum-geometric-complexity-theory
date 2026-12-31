module

public import QGCT.Quantum.DuplexSide
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Crossing frequencies for the two-way cut

The two source arguments give a union bound on the clean event.
The smaller target argument alone gives the active-event bound.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics
open QGCT.Quantum.Backbone QGCT.Quantum.Components

namespace QGCT.Quantum.Cone.Duplex

variable {m q : ℕ} (C : Circuit signature (m*m) 1)

def trials (q : ℕ) (p : C.Slot) :=
  univ.filter fun x : Trial m q => p ∈ crossings C (queries x)

def charge (q : ℕ) (p : C.Slot) : ℝ :=
  ((trials C q p).card : ℝ) / Fintype.card (Trial m q)

lemma charge_unit (hq : 1 ≤ q) (p : C.Slot) : charge C q p ≤ 1 := by
  rw [charge,div_le_iff₀ (positive m hq),one_mul]
  exact_mod_cast card_le_univ _

lemma charge_nonneg (q : ℕ) (p : C.Slot) : 0 ≤ charge C q p := by
  unfold charge
  positivity


lemma charge_source (hq : 1 ≤ q) (p : C.Slot) :
    charge C q p * side C (C.slotWire p) ≤ 2*q := by
  let A := children C (C.slotWire p)
  let avoid (w : Wire (m*m) C.size) := avoids (Perm (Fin m)) q (inputs C w)
  have hs : trials C q p ⊆ A.biUnion avoid := by
    intro x hx
    obtain ⟨w,hw,hd⟩ := free_source C (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨w,hw,mem_filter.mpr
      ⟨mem_univ _,disjoint_of_subset_right subset_union_right hd⟩⟩
  have ht (w) (hw : w ∈ A) :
      (avoid w).card * side C (C.slotWire p) ≤ Fintype.card (Trial m q) * q := by
    apply (Nat.mul_le_mul_left _ (side_le C _ w hw)).trans
    rcases le_total (inputs C w).card 1 with h | h
    · rw [span,max_eq_left h,mul_one]
      exact (card_le_univ _).trans (Nat.le_mul_of_pos_right _ hq)
    · rw [span,max_eq_right h]
      exact avoids_card hq _
  have hu : (trials C q p).card * side C (C.slotWire p) ≤ 2*q*Fintype.card (Trial m q) := by
    apply (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)).trans
    rw [sum_mul]
    apply (sum_le_sum ht).trans
    rw [sum_const,smul_eq_mul]
    have h : A.card ≤ 2 := child_count C _
    exact (Nat.mul_le_mul_right _ h).trans_eq (by ring)
  rw [charge,div_mul_eq_mul_div,div_le_iff₀ (positive m hq)]
  exact_mod_cast hu

lemma charge_target (hm : 4 < m) (hq : 1 ≤ q) (hq' : q ≤ m) (p : C.Slot) :
    charge C q p * q ≤ 25 * side C (.gate p.1) := by
  obtain ⟨w,hw,he⟩ := attained C (.gate p.1) ⟨_,slot_in (C := C) p⟩
  let B := inputs C w
  have hs : trials C q p ⊆ univ.filter fun x : Trial m q => ¬Disjoint B (queries x) :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _,active_target C (mem_filter.mp hx).2 w hw⟩
  have ht := (Nat.mul_le_mul_right q (card_le_card hs)).trans (hits_card hm hq' B)
  have hu : (trials C q p).card * q ≤ 25 * side C (.gate p.1) * Fintype.card (Trial m q) := by
    rw [Nat.mul_comm _ (Fintype.card _),← he]
    exact ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_right _ _)))
  rw [charge,div_mul_eq_mul_div,div_le_iff₀ (positive m hq)]
  exact_mod_cast hu

variable {C : Circuit signature (m*m) 1}

lemma total_trials (hm : 20 ≤ m) (hq : 8 ≤ q)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (m*m)*Fintype.card (Trial m q) ≤ 16 * ∑ p, (trials C q p).card := by
  have h := sum_le_sum (s := univ) (fun x (_ : x ∈ (univ : Finset (Trial m q))) =>
    demand (by omega) hc x.1 (red x))
  have hb : (∑ x : Trial m q, (crossings C (queries x)).card) =
      ∑ p, (trials C q p).card := by
    simp only [trials,card_filter,mem_filter,mem_univ,true_and,crossings]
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

theorem total_charge (hm : 20 ≤ m) (hq : 8 ≤ q)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (m:ℝ)*m ≤ 16 * ∑ p, charge C q p := by
  unfold charge
  rw [← sum_div,← mul_div_assoc,le_div_iff₀ (positive m (by omega : 1 ≤ q))]
  exact_mod_cast total_trials hm hq hc

end QGCT.Quantum.Cone.Duplex
