module

public import QGCT.Langlands.ArithmeticPairs
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The precise matrix obstruction in one test dimension

The obstruction is equivalent to a pair of `n`-dimensional complex
matrices of exponent dividing `n` with identical powered traces but
different characters. To get this single test dimension, repeat a
smaller witness a common number of times. Tensoring with an identity
scales each trace by its size and preserves the ambiguity.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix
open scoped Kronecker

namespace QGCT.Langlands.Arithmetic

variable {W : Type*} [Fintype W] [DecidableEq W] {n r : ℕ} {A B : Matrix W W ℂ}

theorem SpectralWitness.reindex {Y : Type*} [Fintype Y] [DecidableEq Y]
    (h : SpectralWitness r n A B) (e : W ≃ Y) :
    SpectralWitness r n (Matrix.reindexAlgEquiv ℂ ℂ e A) (Matrix.reindexAlgEquiv ℂ ℂ e B) := by
  obtain ⟨k,hk⟩ := h.different
  refine ⟨?_, ?_, ⟨k, ?_⟩, fun j => ?_⟩
  · rw [← map_pow, h.left, map_one]
  · rw [← map_pow, h.right, map_one]
  · rwa [← map_pow, ← map_pow, Matrix.trace_map, Matrix.trace_map]
  · rw [← map_pow, ← map_pow, Matrix.trace_map, Matrix.trace_map, h.powered]

theorem kronecker_identity_pow (M : Matrix W W ℂ) (d j : ℕ) :
    (M ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) ^ j =
      (M ^ j) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, Matrix.one_kronecker_one]
  | succ j ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← pow_succ]

theorem SpectralWitness.repeat {d : ℕ} (h : SpectralWitness r n A B) (hd : d ≠ 0) :
    SpectralWitness r n (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
      (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  obtain ⟨k,hk⟩ := h.different
  refine ⟨?_, ?_, ⟨k, ?_⟩, fun j => ?_⟩
  · rw [kronecker_identity_pow, h.left, Matrix.one_kronecker_one]
  · rw [kronecker_identity_pow, h.right, Matrix.one_kronecker_one]
  · rw [kronecker_identity_pow, kronecker_identity_pow, Matrix.trace_kronecker,
      Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin]
    exact fun he => hk (mul_right_cancel₀ (Nat.cast_ne_zero.mpr hd : (d : ℂ) ≠ 0) he)
  · rw [kronecker_identity_pow, kronecker_identity_pow, Matrix.trace_kronecker,
      Matrix.trace_kronecker, mul_pow, mul_pow, h.powered]

theorem SpectralWitness.not_isConj (h : SpectralWitness r n A B) (hn : n ≠ 0) :
    ¬ IsConj (Units.ofPowEqOne A n h.left hn) (Units.ofPowEqOne B n h.right hn) := by
  obtain ⟨k,hk⟩ := h.different
  intro hc
  obtain ⟨U,hU⟩ := isConj_iff.mp (IsConj.pow k hc)
  have he := congrArg (fun M : GL W ℂ => M.val.trace) hU
  rw [Units.val_mul, Units.val_mul, Matrix.trace_units_conj, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val] at he
  exact hk he

theorem SpectralWitness.exceptional (h : SpectralWitness r n A B) (hr : r ≠ 0) (hn : n ≠ 0) :
    Exceptional r n := by
  by_contra hg
  apply h.not_isConj hn
  apply isConj_of_powered_traces hr hn (Units.pow_ofPowEqOne _ _) (Units.pow_ofPowEqOne _ _) hg
  intro j
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  exact h.powered j

/-- Every exceptional pair has a witness in dimension exactly `n`. -/
theorem exists_spectralWitness (hn : n ≠ 0) (he : Exceptional r n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, SpectralWitness r n A B := by
  rcases he with ⟨hr,⟨m,rfl⟩,hm⟩ | ⟨d,hd,hr,hdiv⟩
  · obtain ⟨A,B,h⟩ := exists_paired_witness (m := m) (by omega) hr
    have hc : Fintype.card (Bool × Fin m) = 2 * m := by simp
    exact ⟨_,_, h.reindex (Fintype.equivFinOfCardEq hc)⟩
  · obtain ⟨A,B,h⟩ := exists_orbit_witness hd.one_lt hr hdiv
    have hdv : d ∣ n := (dvd_pow_self d (by decide : 2 ≠ 0)).trans hdiv
    have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdv) hd.pos
    have hc : Fintype.card (Fin d × Fin (n / d)) = n := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_div_cancel' hdv]
    exact ⟨_,_, (h.repeat hpos.ne').reindex (Fintype.equivFinOfCardEq hc)⟩

theorem exists_spectralWitness_iff (hr : r ≠ 0) (hn : n ≠ 0) :
    (∃ A B : Matrix (Fin n) (Fin n) ℂ, SpectralWitness r n A B) ↔ Exceptional r n :=
  ⟨fun ⟨_,_,h⟩ => h.exceptional hr hn, exists_spectralWitness hn⟩

end QGCT.Langlands.Arithmetic
