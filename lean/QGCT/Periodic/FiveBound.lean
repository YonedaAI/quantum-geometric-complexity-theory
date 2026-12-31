module

public import QGCT.Periodic.Components

/-!
# A four-coordinate witness inside a five-coordinate observation

This bound applies to matrices over the complex numbers of arbitrary
finite order, even when their unsampled traces are irrational.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset Matrix

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4000 in
private theorem small_check :
    ∀ q : Fin 79, -5 * primitive q 1 + 2 * primitive q 3 + 3 * primitive q 4 +
      3 * primitive q 5 ≤ 3 * ((q.val.totient : ℕ) : ℤ) := by decide +kernel

theorem five_weight {q : ℕ} (hq : 0 < q) :
    -5 * weight q 1 + 2 * weight q 3 + 3 * weight q 4 + 3 * weight q 5 ≤ 3 := by
  have he : -5 * primitive q 1 + 2 * primitive q 3 + 3 * primitive q 4 +
      3 * primitive q 5 ≤ 3 * (q.totient : ℤ) := by
    by_cases h : 14 ≤ q.totient
    · exact (primitive_small hq).trans (by omega)
    have hh := conductor hq (by omega)
    exact small_check ⟨q,by omega⟩
  unfold weight
  simp only [← mul_div_assoc,← add_div]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq) : 0 < (q.totient : ℚ))).mpr
  exact_mod_cast he

theorem five_bound {W : Type*} [Fintype W] [DecidableEq W] {n : ℕ} {U : Matrix W W ℂ}
    (hn : n ≠ 0) (hu : U ^ n = 1) (t : ℕ → ℚ)
    (ht : ∀ d : ℕ, 1 ≤ d → d ≤ 5 → (U ^ d).trace = (t d : ℂ)) :
    -5 * t 1 + 2 * t 3 + 3 * t 4 + 3 * t 5 ≤ 3 * Fintype.card W := by
  obtain ⟨q,hq,hv⟩ := decompose hn hu
  have h := sum_le_sum (s := (univ : Finset W))
    (fun i _ => five_weight (hq i).1)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at h
  rw [hv 1 _ (ht _ (by decide) (by decide)),hv 3 _ (ht _ (by decide) (by decide)),
    hv 4 _ (ht _ (by decide) (by decide)),hv 5 _ (ht _ (by decide) (by decide)),
    mul_comm _ 3] at h
  exact h

def BinaryTrace {W : Type*} [Fintype W] [DecidableEq W] (U : Matrix W W ℂ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 5 → (U ^ d).trace = 2 ^ d

theorem fifty {W : Type*} [Fintype W] [DecidableEq W] {n : ℕ} {U : Matrix W W ℂ}
    (hn : n ≠ 0) (hu : U ^ n = 1) (ht : BinaryTrace U) : 50 ≤ Fintype.card W := by
  have h := five_bound hn hu (fun d => 2 ^ d) fun d hd hl => by simpa using ht d hd hl
  have : (50 : ℚ) ≤ Fintype.card W := by norm_num at h; linarith
  exact_mod_cast this

end QGCT.Periodic
