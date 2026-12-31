module

public import QGCT.Quantum.ConeFrequency
import Mathlib.Tactic.Linarith

/-!
# Summing charges over powers of two

A slot with support expansion at most 2^d can occur with substantial
frequency across at most d plus a constant many scales. The two tails
of the sum are geometric.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Cone

private lemma small_scales {f : ℕ → ℝ} {A : ℝ} (ha : 0 < A)
    (h : ∀ i, f i * A ≤ 2^i) {a : ℕ} (hle : (2:ℝ)^a ≤ A) :
    ∑ i ∈ range a, f i ≤ 1 := by
  have hh (k : ℕ) : (∑ i ∈ range k, f i) * A + 1 ≤ 2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,add_mul,pow_succ]
      linarith only [h k,ih]
  apply le_of_mul_le_mul_right _ ha
  linarith only [hh a,hle]

private lemma large_scales {f : ℕ → ℝ} {L : ℕ}
    (h : ∀ i, f i * 2^i ≤ (2:ℝ)^L) (k : ℕ) :
    ∑ i ∈ range k, f (L+i) ≤ 2 := by
  have he (i : ℕ) : f (L+i) * 2^i ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^L by positivity)
    have hi := h (L+i)
    rw [pow_add] at hi
    linarith only [hi]
  have hh : (∑ i ∈ range k, f (L+i)) * 2^k + 2 ≤ (2:ℝ)*2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,pow_succ]
      linarith only [he k,ih]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^k by positivity)
  linarith only [hh]

theorem dyadic {A B d : ℕ} (ha : 0 < A) (hb : B ≤ A*2^d)
    (f : ℕ → ℝ) (h₀ : ∀ i, 0 ≤ f i) (h₁ : ∀ i, f i ≤ 1)
    (hs : ∀ i, f i * A ≤ 2^i) (ht : ∀ i, f i * 2^i ≤ 25*B) (K : ℕ) :
    ∑ i ∈ range K, f i ≤ d+9 := by
  let a := Nat.log 2 A
  have hlo : (2:ℝ)^a ≤ A := by exact_mod_cast Nat.pow_log_le_self 2 ha.ne'
  have hhi : 25*(B:ℝ) ≤ (2:ℝ)^(a+(d+6)) := by
    have hA : A < 2^(a+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hB := hb.trans (Nat.mul_le_mul_right (2^d) hA.le)
    have h' : 25*B ≤ 2^(a+(d+6)) := by
      rw [pow_succ] at hB
      rw [pow_add,pow_add]
      have hu := Nat.zero_le (2^a*2^d)
      linarith only [hB,hu]
    exact_mod_cast h'
  have hsmall := small_scales (by exact_mod_cast ha : (0:ℝ) < A) hs hlo
  have hlarge := large_scales (f := f) (L := a+(d+6)) (fun i => (ht i).trans hhi) K
  have hmiddle : ∑ i ∈ range (d+6), f (a+i) ≤ d+6 := by
    simpa using sum_le_sum (s := range (d+6)) (fun i _ => h₁ (a+i))
  have hsum : (∑ i ∈ range K, f i) ≤ ∑ i ∈ range (a+(d+6)+K), f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => h₀ i)
  rw [sum_range_add,sum_range_add] at hsum
  linarith only [hsum,hsmall,hmiddle,hlarge]

variable {m : ℕ} (C : Circuit signature (m*m) 1)

theorem charge_scales (hm : 4 < m) {K d : ℕ} (hk : 2^K ≤ m) (p : C.Slot)
    (hd : span C (.gate p.1) ≤ span C (C.slotWire p) * 2^d) :
    ∑ i ∈ range K, charge C (2^i) p ≤ d+9 := by
  let f (i : ℕ) := if i < K then charge C (2^i) p else 0
  have hq0 (i : ℕ) : 1 ≤ 2^i := Nat.succ_le_of_lt (by positivity)
  have h0 (i) : 0 ≤ f i := by
    unfold f
    split
    · exact charge_nonneg _ _ _
    · exact le_rfl
  have h1 (i) : f i ≤ 1 := by
    unfold f
    split
    · exact charge_unit _ (hq0 i) _
    · norm_num
  have hs (i) : f i * span C (C.slotWire p) ≤ 2^i := by
    unfold f
    split
    · simpa using charge_source C (hq0 i) p
    · simp
  have ht (i) : f i * 2^i ≤ 25*span C (.gate p.1) := by
    unfold f
    split
    · rename_i hi
      have hq := (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le).trans hk
      simpa using charge_target C hm (hq0 i) hq p
    · simp
  have he : (∑ i ∈ range K, charge C (2^i) p) = ∑ i ∈ range K, f i :=
    sum_congr rfl fun _ hi => (ite_eq_left (mem_range.mp hi)).symm
  rw [he]
  exact dyadic (show 0 < span C (C.slotWire p) from Nat.lt_of_succ_le (le_max_left 1 _)) hd f h0 h1 hs ht K

end QGCT.Quantum.Cone
