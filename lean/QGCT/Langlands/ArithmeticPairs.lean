module

public import QGCT.Langlands.ArithmeticOrbit

/-!
# The even-index obstruction

Write the subgroup order as `2m` with `m > 1`. Present the regular
diagonal as the `m` pairs `±ζ^i`, with `ζ` a primitive `2m`-th root.
Move the second pair to the first in one matrix, and the first to the
second in the other. Odd traces vanish in both matrices, while even
traces agree or differ by a sign. At even index the sign is lost.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.Langlands.Arithmetic

variable {m r : ℕ} {ζ : ℂ}

/-- Replace the pair indexed by `a` by the two entries `±u`. -/
def replacePair (ζ : ℂ) (a : Fin m) (u : ℂ) : Matrix (Bool × Fin m) (Bool × Fin m) ℂ :=
  diagonal fun x =>
    let v := if x.2 = a then u else ζ ^ x.2.val
    if x.1 then -v else v

theorem replacePair_pow (hz : ζ ^ (2 * m) = 1) (a : Fin m)
    {u : ℂ} (hu : u ^ (2 * m) = 1) : replacePair ζ a u ^ (2 * m) = 1 := by
  rw [replacePair, Matrix.diagonal_pow, ← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  have he : Even (2 * m) := even_iff_two_dvd.mpr (dvd_mul_right 2 m)
  funext x
  rw [Pi.pow_apply]
  have hv : (ζ ^ x.2.val) ^ (2 * m) = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
  by_cases h : x.2 = a <;> cases x.1 <;> simp only [h, ite_true,
    ite_false, Bool.false_eq_true, he.neg_pow, hu, hv]

theorem replacePair_trace (ζ : ℂ) (a : Fin m) (u : ℂ) (j : ℕ) :
    (replacePair ζ a u ^ j).trace =
      ((-1 : ℂ) ^ j + 1) * ((∑ i : Fin m, (ζ ^ j) ^ i.val) + (u ^ j - (ζ ^ j) ^ a.val)) := by
  let v := fun i : Fin m => if i = a then u else ζ ^ i.val
  have he (i : Fin m) : (v i) ^ j = (ζ ^ j) ^ i.val +
      (if i = a then u ^ j - (ζ ^ j) ^ a.val else 0) := by
    by_cases hi : i = a
    · subst i
      simp [v]
    · simp only [v, ite_eq_right hi, add_zero, ← pow_mul]
      rw [Nat.mul_comm]
  have hs : ∑ i : Fin m, (v i) ^ j =
      (∑ i : Fin m, (ζ ^ j) ^ i.val) + (u ^ j - (ζ ^ j) ^ a.val) := by
    simp_rw [he]
    rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
  rw [replacePair, Matrix.diagonal_pow, Matrix.trace_diagonal, Fintype.sum_prod_type,
    Fintype.sum_bool]
  change (∑ i : Fin m, (-v i) ^ j) + (∑ i : Fin m, v i ^ j) = _
  simp_rw [neg_pow (v _) j]
  rw [← mul_sum, hs, add_mul, one_mul]

theorem pair_sum_zero (hz : ζ ^ (2 * m) = 1) {j : ℕ} (hj : Even j) (hne : ζ ^ j ≠ 1) :
    ∑ i : Fin m, (ζ ^ j) ^ i.val = 0 := by
  apply sum_powers_zero _ hne
  obtain ⟨b,rfl⟩ := even_iff_two_dvd.mp hj
  rw [← pow_mul, Nat.mul_right_comm, pow_mul, hz, one_pow]

theorem paired_witness (hm : 1 < m) (hr : 2 ∣ r) (hz : IsPrimitiveRoot ζ (2 * m)) :
    SpectralWitness r (2 * m) (replacePair ζ ⟨1,hm⟩ 1)
      (replacePair ζ ⟨0,Nat.zero_lt_of_lt hm⟩ ζ) := by
  have ha (j : ℕ) : (replacePair ζ ⟨1,hm⟩ 1 ^ j).trace =
      ((-1 : ℂ) ^ j + 1) * ((∑ i : Fin m, (ζ ^ j) ^ i.val) + (1 - ζ ^ j)) := by
    rw [replacePair_trace, one_pow, pow_one]
  have hb (j : ℕ) : (replacePair ζ ⟨0,Nat.zero_lt_of_lt hm⟩ ζ ^ j).trace =
      ((-1 : ℂ) ^ j + 1) * ((∑ i : Fin m, (ζ ^ j) ^ i.val) + (ζ ^ j - 1)) := by
    rw [replacePair_trace, pow_zero]
  refine ⟨replacePair_pow hz.pow_eq_one _ (one_pow _),
    replacePair_pow hz.pow_eq_one _ hz.pow_eq_one, ⟨2,?_⟩, fun j => ?_⟩
  · have hne := hz.pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by omega)
    rw [ha, hb, pair_sum_zero hz.pow_eq_one (even_iff_two_dvd.mpr (dvd_refl _)) hne]
    norm_num
    intro he
    apply hne
    linear_combination -he / 2
  · rw [ha, hb]
    rcases Nat.even_or_odd (j / Nat.gcd r j) with he | ho
    · by_cases hh : ζ ^ (j / Nat.gcd r j) = 1
      · rw [hh]
      have hj := (even_iff_two_dvd.mp he).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r j))
      have hg : Even (Nat.gcd r j) := even_iff_two_dvd.mpr (Nat.dvd_gcd hr hj)
      rw [pair_sum_zero hz.pow_eq_one he hh, zero_add, zero_add, ← neg_sub (ζ ^ _) 1, mul_neg,
        hg.neg_pow]
    · rw [ho.neg_one_pow, neg_add_cancel, zero_mul, zero_mul]

theorem exists_paired_witness (hm : 1 < m) (hr : 2 ∣ r) :
    ∃ A B : Matrix (Bool × Fin m) (Bool × Fin m) ℂ, SpectralWitness r (2 * m) A B :=
  ⟨_,_, paired_witness hm hr (Complex.isPrimitiveRoot_exp _ (by omega))⟩

end QGCT.Langlands.Arithmetic
