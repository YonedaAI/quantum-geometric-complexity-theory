module

public import QGCT.Periodic.Average

/-!
# Certificates for the dimension of rational partial characters

No integrality assumption on eigenvalue multiplicities after descent to
rational conjugacy classes is made. Each original eigenvalue contributes
one normalized primitive character in every sampled rational coordinate.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset Matrix

variable {W : Type*} [Fintype W] [DecidableEq W] {n : ℕ} {U : Matrix W W ℂ}

theorem decompose (hn : n ≠ 0) (hu : U ^ n = 1) :
    ∃ q : W → ℕ, (∀ i, 0 < q i ∧ q i ∣ n) ∧
      ∀ d (t : ℚ), (U ^ d).trace = (t : ℂ) → (∑ i, weight (q i) d) = t := by
  let : NeZero n := ⟨hn⟩
  obtain ⟨z,hz,ht⟩ := spectrum hn hu
  let q := fun i => orderOf (z i)
  have hd (i : W) : q i ∣ n := orderOf_dvd_of_pow_eq_one (hz i)
  have hp (i : W) : 0 < q i := Nat.pos_of_dvd_of_pos (hd i) (NeZero.pos n)
  refine ⟨q,fun i => ⟨hp i,hd i⟩,?_⟩
  intro d t h
  have hs (u : (ZMod n)ˣ) : (∑ i, (z i ^ exponent u) ^ d) = (t : ℂ) := by
    have hpower (i : W) : (z i ^ d) ^ n = 1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,hz,one_pow]
    have e := coprime_sum hn hpower (ZMod.val_coe_unit_coprime u) ((ht d).symm.trans h)
    refine (sum_congr rfl fun i _ => ?_).trans e
    rw [← pow_mul,← pow_mul,Nat.mul_comm]
    rfl
  have he (i : W) : (∑ u : (ZMod n)ˣ, (z i ^ exponent u) ^ d) =
      (Nat.totient n : ℂ) * (weight (q i) d : ℂ) := by
    let : NeZero (q i) := ⟨(hp i).ne'⟩
    exact average (hd i) (IsPrimitiveRoot.orderOf _) _
  have heq := sum_comm (s := (univ : Finset W)) (t := (univ : Finset (ZMod n)ˣ))
    (f := fun i u => (z i ^ exponent u) ^ d)
  simp_rw [he,hs] at heq
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul,ZMod.card_units_eq_totient] at heq
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_sum]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos n)).ne') heq

theorem dual (hn : n ≠ 0) (hu : U ^ n = 1) (D : Finset ℕ)
    (a t : ℕ → ℚ) (c : ℚ) (ht : ∀ d ∈ D, (U ^ d).trace = (t d : ℂ))
    (h : ∀ q, 0 < q → q ∣ n → (∑ d ∈ D, a d * weight q d) ≤ c) :
    (∑ d ∈ D, a d * t d) ≤ Fintype.card W * c := by
  obtain ⟨q,hq,hv⟩ := decompose hn hu
  calc
    _ = ∑ d ∈ D, ∑ i, a d * weight (q i) d := by
      refine sum_congr rfl fun d hd => ?_
      rw [← mul_sum,hv d (t d) (ht d hd)]
    _ = ∑ i, ∑ d ∈ D, a d * weight (q i) d := sum_comm
    _ ≤ ∑ _ : W, c := sum_le_sum fun i _ => h _ (hq i).1 (hq i).2
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

end QGCT.Periodic
