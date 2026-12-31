module

public import QGCT.Langlands.ArithmeticCyclotomic

/-!
# Cyclic orbits with identical powered traces

For any integer `d > 1` dividing the index with `d²` dividing the
subgroup order, compare the regular diagonal of the `d`-th roots of
unity with its rotation by a primitive `d²`-th root. They give distinct
characters but identical powered traces in dimension `d`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.Langlands.Arithmetic

variable {W : Type*} [Fintype W] [DecidableEq W] {n r d : ℕ}

/-- Matrix data witnessing loss of conjugacy information at a prescribed
index `r` and subgroup order `n`. -/
structure SpectralWitness (r n : ℕ) (A B : Matrix W W ℂ) : Prop where
  left : A ^ n = 1
  right : B ^ n = 1
  different : ∃ k : ℕ, (A ^ k).trace ≠ (B ^ k).trace
  powered : ∀ j : ℕ, (A ^ (j / Nat.gcd r j)).trace ^ Nat.gcd r j =
    (B ^ (j / Nat.gcd r j)).trace ^ Nat.gcd r j

/-- Vanishing of a full sum of nontrivial roots of unity. -/
theorem sum_powers_zero {z : ℂ} (hz : z ^ d = 1) (hne : z ≠ 1) :
    ∑ i : Fin d, z ^ i.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => z ^ j)]
  have he := geom_sum_mul z d
  rw [hz, sub_self] at he
  exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne)

/-- A diagonal orbit of roots of unity. -/
def orbitMatrix (d : ℕ) (ζ : ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  diagonal fun i => ζ ^ i.val

theorem orbitMatrix_pow {ζ : ℂ} (hz : ζ ^ d = 1) : orbitMatrix d ζ ^ d = 1 := by
  rw [orbitMatrix, Matrix.diagonal_pow, ← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext i
  rw [Pi.pow_apply, ← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]

theorem orbitMatrix_trace_zero {ζ : ℂ} (hz : IsPrimitiveRoot ζ d) {j : ℕ} (hj : ¬d ∣ j) :
    (orbitMatrix d ζ ^ j).trace = 0 := by
  rw [orbitMatrix, Matrix.diagonal_pow, Matrix.trace_diagonal]
  have h (i : Fin d) : ((fun l : Fin d => ζ ^ l.val) ^ j) i = (ζ ^ j) ^ i.val := by
    rw [Pi.pow_apply, ← pow_mul, Nat.mul_comm, pow_mul]
  simp_rw [h]
  apply sum_powers_zero _ ((hz.pow_eq_one_iff_dvd j).not.mpr hj)
  rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]

theorem orbit_witness {ζ u : ℂ} (hd : 1 < d) (hr : d ∣ r) (hn : d ^ 2 ∣ n)
    (hz : IsPrimitiveRoot ζ d) (hu : IsPrimitiveRoot u (d ^ 2)) :
    SpectralWitness r n (orbitMatrix d ζ) (u • orbitMatrix d ζ) := by
  have hd0 := Nat.zero_lt_of_lt hd
  have hA := orbitMatrix_pow hz.pow_eq_one
  have hAn : orbitMatrix d ζ ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one hA).trans ((dvd_pow_self d (by decide : 2 ≠ 0)).trans hn))
  refine ⟨hAn, ?_, ⟨d, ?_⟩, fun j => ?_⟩
  · rw [smul_pow, (hu.pow_eq_one_iff_dvd n).mpr hn, hAn, one_smul]
  · rw [smul_pow, hA, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
    have hpow : u ^ d ≠ 1 := hu.pow_ne_one_of_pos_of_lt hd0.ne' (by
      rw [pow_two]
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left hd hd0)
    intro he
    apply hpow
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hd0.ne' : (d : ℂ) ≠ 0)
      (he.symm.trans (one_mul _).symm)
  · rw [smul_pow, Matrix.trace_smul, smul_eq_mul]
    by_cases ht : d ∣ j / Nat.gcd r j
    · have hj := ht.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r j))
      have hdj : d ^ 2 ∣ j / Nat.gcd r j * Nat.gcd r j := by
        rw [pow_two]
        exact Nat.mul_dvd_mul ht (Nat.dvd_gcd hr hj)
      rw [mul_pow, ← pow_mul, (hu.pow_eq_one_iff_dvd _).mpr hdj, one_mul]
    · rw [orbitMatrix_trace_zero hz ht, mul_zero]

theorem exists_orbit_witness (hd : 1 < d) (hr : d ∣ r) (hn : d ^ 2 ∣ n) :
    ∃ A B : Matrix (Fin d) (Fin d) ℂ, SpectralWitness r n A B := by
  have hd0 := Nat.zero_lt_of_lt hd
  exact ⟨_,_, orbit_witness hd hr hn (Complex.isPrimitiveRoot_exp _ hd0.ne')
    (Complex.isPrimitiveRoot_exp _ (pow_ne_zero _ hd0.ne'))⟩

end QGCT.Langlands.Arithmetic
