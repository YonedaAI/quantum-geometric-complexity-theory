module

public import QGCT.Gap.SparseWitness
public import QGCT.Batch.Dichotomy

/-!
# Polynomial distortion in terms of bounded-arity lower-bound evidence

A reverse transfer from ordinary gate lower bounds to finite
witnesses, losing a polynomial factor, is equivalent to polynomial
distortion. The reverse implication loses at most a factor of two
when converting a witness guarantee into a global price.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Sparse

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

open Round (budget level)
open Balance (paid Tables mem_paid)
open Zone (Label)

variable {D : Set (Pool n)} {w : D → Label b k}

def Evidence (f : BooleanFunction n) (d : ℕ) :=
  ∀ b : ℕ, d*b ≤ complexity interpretation (single f) → Witness b f

theorem Evidence.positive (h : Evidence f d) : 0 < d := by
  by_contra! he
  have hh := h (complexity interpretation (single f)+1)
    (by rw [Nat.eq_zero_of_le_zero he,zero_mul]; omega)
  exact Nat.not_succ_le_self _ hh.sound

theorem evidence_of_factor (hd : 0 < d) (h : HasFactor {f} d) : Evidence f d := by
  intro b hb
  apply witness_complete
  have hm := hasFactor_iff_maximum.mp h
  rw [show poolCost {f} = _ from optimalPrice_singleton f] at hm
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd)
  exact (show (d:ℝ)*b ≤ complexity interpretation (single f) by exact_mod_cast hb).trans hm

theorem one_floor (h : 0 < complexity interpretation (single f)) : 1 ≤ maximumPrice {f} := by
  have hf : f ∉ inputs n := by
    intro hf
    have hm := (optimalPrice n).mono (Set.singleton_subset_iff.mpr hf)
    rw [optimalPrice_singleton,(optimalPrice n).free] at hm
    exact h.not_ge hm
  have hh : f ∈ paid {f} := (mem_paid _ _).mpr ⟨rfl,hf⟩
  exact le_trans (by exact_mod_cast card_pos.mpr ⟨f,hh⟩ : (1:ℝ) ≤ (paid {f}).card)
    (count_lower _)

theorem two_floor (h : 2 ≤ complexity interpretation (single f)) : 2 ≤ maximumPrice {f} := by
  rw [price_eq_infimum]
  apply le_ciInf
  intro N
  rw [le_div_iff₀ (by positivity)]
  have hu := two_gate_floor (R:=rules n) le_rfl
    (produces_iff.mp (batchCost_spec {f} (N+1))) h
  exact_mod_cast hu

theorem Evidence.factor (h : Evidence f d) : HasFactor {f} (2*d) := by
  have hd := h.positive
  rw [hasFactor_iff_maximum,show poolCost {f} = _ from optimalPrice_singleton f]
  by_cases hl : 2 ≤ complexity interpretation (single f)
  · have hp := two_floor hl
    let P := maximumPrice {f}
    let b := ⌈P⌉₊ + 1
    have he : complexity interpretation (single f) < d*b := by
      by_contra! hu
      have hh := (fraction_gt b).trans_le (h b hu).price
      have hs := Nat.le_ceil P
      unfold b at hh
      rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hh
      exact hh.not_ge hs
    have hm : (b:ℝ) ≤ 2*P := by
      have hh := Nat.ceil_lt_add_one (show 0 ≤ P from Zone.global_nonneg _)
      change 2 ≤ P at hp
      unfold b
      push_cast
      linarith only [hh,hp]
    have hu : (complexity interpretation (single f):ℝ) ≤ d*(b:ℝ) := by exact_mod_cast he.le
    apply hu.trans
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos (complexity interpretation (single f)) with he|he
  · rw [he,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Zone.global_nonneg _)
  have hu := one_floor he
  exact le_trans (by exact_mod_cast (by omega : complexity interpretation (single f) ≤ 2*d))
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hu)

theorem polynomial_iff : PolynomialDistortion ↔
    ∃ d : ℕ → ℕ, PolynomiallyBounded d ∧ ∀ n, ∀ f : BooleanFunction n, Evidence f (d n) := by
  constructor
  · rintro ⟨d,hd,hh⟩
    exact ⟨fun n => d n+1,by fun_prop,
      fun n f => evidence_of_factor (Nat.succ_pos _) ((hh n f).mono (Nat.le_succ _))⟩
  rintro ⟨d,hd,hh⟩
  exact ⟨fun n => 2*d n,by fun_prop,fun n f => (hh n f).factor⟩

end QGCT.Gap.Library.Sparse
