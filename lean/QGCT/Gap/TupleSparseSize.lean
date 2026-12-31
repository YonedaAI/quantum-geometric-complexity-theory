module

public import QGCT.Gap.TupleSparseFactor

/-!
# Bounding both arity and loss independently of the column count

There can be only one identically false column and every
other column contributes at least one incidence. Polynomial
row weight therefore makes the address overhead logarithmic
and the cost comparison polynomial in the data arity.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Sparse

variable {v : Fin k → BooleanFunction n} {q R t : ℕ}
  {i j : Fin k} {x : BitString n}


variable {p : ℕ}

theorem incidences (hv : Function.Injective v) (ht : Weight v t) :
    k ≤ 2^n*t+1 := by
  let A := univ.biUnion (row v)
  let B := univ.filter fun i => v i = fun _ => false
  have hB : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact hv ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hA : A.card ≤ 2^n*t := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (s:=univ) (fun x _ => ht x)).trans_eq
    simp
  have hu : univ ⊆ A ∪ B := by
    intro i _
    by_cases h : ∃ x, v i x = true
    · obtain ⟨x,hx⟩ := h
      exact mem_union_left _ (mem_biUnion.mpr ⟨x,mem_univ _,active.mpr hx⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
      funext fun x => Bool.not_eq_true _ |>.mp (fun hx => h ⟨x,hx⟩)⟩)
  have he := ((card_le_card hu).trans (card_union_le _ _)).trans (Nat.add_le_add hA hB)
  simpa using he

theorem rounds_bound (hn : 0 < n) (hk : 0 < k) (hv : Function.Injective v) (ht : Weight v t)
    (hu : t ≤ 2^n) : rounds n k ≤ 4*n := by
  have h₁ := (incidences hv ht).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)
  have h₂ : k < 2^(n+n+1) := by
    have hp : 1 < 2^(n+n) := one_lt_pow₀ (by decide) (by omega)
    rw [pow_succ]
    rw [← pow_add] at h₁
    omega
  have hh := Nat.log_lt_of_lt_pow hk.ne' h₂
  unfold rounds
  omega

theorem short_bound (hn : 0 < n) (hk : 0 < k) (hv : Function.Injective v) (ht : Weight v t)
    (hp : t ≤ n^p) (hbig : 9*n^(p+1) ≤ 2^n) :
    rounds n k ≤ 4*n ∧ queries n k t ≤ 8*n^(p+1) ∧ extra n k t ≤ n := by
  have hu : t ≤ 2^n := by
    apply hp.trans
    apply le_trans _ hbig
    have hp' : n^p ≤ n^(p+1) := Nat.pow_le_pow_right hn (Nat.le_succ _)
    omega
  have hr := rounds_bound hn hk hv ht hu
  have hq : queries n k t ≤ 8*n^(p+1) := by
    unfold queries
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hr).trans_eq
    ring
  refine ⟨hr,hq,?_⟩
  have he : queries n k t < 2^n := by
    have : 0 < n^(p+1) := by positivity
    omega
  unfold extra width
  rcases Nat.eq_zero_or_pos (queries n k t) with h|h
  · rw [h,Nat.log_zero_right]
    exact hn
  exact Nat.log_lt_of_lt_pow h.ne' he

end Sparse

end QGCT.Gap.Tuple