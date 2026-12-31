module

public import QGCT.Langlands.ArithmeticRecognition
public import QGCT.Transfer.Phase

/-!
# Verifier phases as constant-field parameters

A Boolean function on a finite witness set specifies a representation
of the quadratic constant-field extension. Every closed point sees a
diagonal sign raised to its degree. The affine L-series determines
exactly the acceptance count for a fixed witness set, equivalently the
isomorphism class of this representation. The coefficient of degree one
also has a formula in terms of the Born probability of the flagged state.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix PowerSeries Finset FiniteField
open scoped PowerSeries.WithPiTopology

namespace QGCT.Langlands.Arithmetic

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Lift the sign diagonal to the general linear group. -/
def phaseUnit (f : W → Bool) : GL W ℂ := Phase.representation (Phase.encode f)

@[simp] theorem phaseUnit_val (f : W → Bool) : (phaseUnit f).val = Phase.matrix f := by
  rw [phaseUnit, Phase.representation_val, Phase.decode_encode]

theorem phaseUnit_sq (f : W → Bool) : phaseUnit f ^ 2 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, phaseUnit_val, Phase.matrix, Matrix.diagonal_pow,
    Units.val_one, ← Matrix.diagonal_one]
  apply congrArg Matrix.diagonal
  funext i
  cases h : f i <;> simp [h]

theorem phase_det_pow (f : W → Bool) (t : PowerSeries ℂ) (d : ℕ) :
    (1 - t • (Phase.matrix f ^ d).map C).det =
      (1 - C ((-1 : ℂ) ^ d) * t) ^ Phase.count f *
      (1 - t) ^ (Fintype.card W - Phase.count f) := by
  rw [Phase.matrix, Matrix.diagonal_pow, Matrix.diagonal_map (map_zero _),
    ← Matrix.diagonal_smul, ← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.det_diagonal]
  have h (i : W) :
      1 - (t • (fun j => C (((fun l => if f l then (-1 : ℂ) else 1) ^ d) j))) i =
        if f i then 1 - C ((-1 : ℂ) ^ d) * t else 1 - t := by
    cases e : f i <;> simp [e, mul_comm]
  simp_rw [h]
  rw [prod_ite, prod_const, prod_const, Phase.count, Quantum.accepting]
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset W)) (fun i => f i = true)
  rw [card_univ] at hcard
  rw [← hcard, Nat.add_sub_cancel_left]

theorem phase_affineL (q : ℕ) (f : W → Bool) :
    affineL q (Phase.matrix f) =
      ((1 + C (q : ℂ) * X) ^ Phase.count f *
       (1 - C (q : ℂ) * X) ^ (Fintype.card W - Phase.count f))⁻¹ := by
  unfold affineL affineDenominator
  apply congrArg Inv.inv
  simpa using phase_det_pow f (C (q : ℂ) * X) 1

theorem coeff_one_phase_affineL (q : ℕ) (f : W → Bool) :
    coeff 1 (affineL q (Phase.matrix f)) =
      (q : ℂ) * ((Fintype.card W : ℂ) - 2 * Phase.count f) := by
  rw [coeff_one_affineL, Phase.trace_eq]

theorem coeff_one_phase_born [Nonempty W] (q : ℕ) (f : W → Bool) :
    coeff 1 (affineL q (Phase.matrix f)) =
      (q : ℂ) * ((Fintype.card W : ℂ) * (1 - 2 * (Phase.born f : ℂ))) := by
  rw [coeff_one_affineL, Phase.trace_born]

theorem phase_affineL_eq_iff_count {q : ℕ} (hq : q ≠ 0) (f g : W → Bool) :
    affineL q (Phase.matrix f) = affineL q (Phase.matrix g) ↔ Phase.count f = Phase.count g := by
  constructor
  · intro h
    have he := congrArg (coeff 1) h
    rw [coeff_one_phase_affineL, coeff_one_phase_affineL] at he
    have ht := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq : (q : ℂ) ≠ 0) he
    exact Nat.cast_injective (R := ℂ)
      (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (sub_right_inj.mp ht))
  · intro h
    rw [phase_affineL, phase_affineL, h]

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- A finite constant-field representation in every characteristic,
with complex coefficients also when the base characteristic is two. -/
def verifierParameter (f : W → Bool) : Gal(Extension k p 2 / k) →* GL W ℂ :=
  parameter k p 2 (phaseUnit f) (phaseUnit_sq f)

@[simp] theorem verifierParameter_frob (f : W → Bool) :
    (verifierParameter k p f (frob k p 2)).val = Phase.matrix f := by
  rw [verifierParameter, parameter_frob, phaseUnit_val]

@[simp] theorem verifierParameter_localFrob (f : W → Bool) (P : Place k) :
    (verifierParameter k p f (localFrob k p 2 P)).val = Phase.matrix f ^ degree P := by
  rw [verifierParameter, parameter_localFrob, Units.val_pow_eq_pow_val, phaseUnit_val]

/-- All even-degree Frobenius images are trivial. -/
theorem verifierParameter_even (f : W → Bool) (P : Place k) (he : Even (degree P)) :
    verifierParameter k p f (localFrob k p 2 P) = 1 := by
  rw [(localFrob_eq_one_iff k p 2 P).mpr (even_iff_two_dvd.mp he), map_one]

/-- Odd-degree places see the original verifier signs. -/
theorem verifierParameter_odd (f : W → Bool) (P : Place k) (ho : Odd (degree P)) :
    verifierParameter k p f (localFrob k p 2 P) = phaseUnit f := by
  obtain ⟨j,hj⟩ := ho
  rw [verifierParameter, parameter_localFrob, hj, pow_succ, pow_mul, phaseUnit_sq, one_pow, one_mul]

theorem verifier_inverseFactor (f : W → Bool) (P : Place k) :
    inverseFactor (verifierParameter k p f (localFrob k p 2 P)).val (degree P) =
      linearFactor (-1) (degree P) ^ Phase.count f *
      linearFactor 1 (degree P) ^ (Fintype.card W - Phase.count f) := by
  rw [verifierParameter_localFrob, inverseFactor, phase_det_pow]
  simp [linearFactor]

theorem verifier_hasProd (f : W → Bool) :
    HasProd (fun P : Place k =>
      (inverseFactor (verifierParameter k p f (localFrob k p 2 P)).val (degree P))⁻¹)
      (affineL (Nat.card k) (Phase.matrix f)) := by
  simpa only [verifierParameter_frob] using
    affine_parameter_inverse_hasProd k p 2 (verifierParameter k p f)

/-- Over a fixed witness space, equality at every place is equivalent to
equality of acceptance counts. -/
theorem verifier_local_eq_iff_count (f g : W → Bool) :
    (∀ P : Place k, inverseFactor (verifierParameter k p f (localFrob k p 2 P)).val (degree P) =
      inverseFactor (verifierParameter k p g (localFrob k p 2 P)).val (degree P)) ↔
    Phase.count f = Phase.count g := by
  rw [← affineL_eq_iff_local, verifierParameter_frob, verifierParameter_frob,
    phase_affineL_eq_iff_count Nat.card_pos.ne']

theorem verifier_conjugate_iff_count (f g : W → Bool) :
    (∃ U : GL W ℂ, ∀ σ, U * verifierParameter k p f σ * U⁻¹ = verifierParameter k p g σ) ↔
    Phase.count f = Phase.count g := by
  rw [← affineL_eq_iff_conjugate, verifierParameter_frob, verifierParameter_frob,
    phase_affineL_eq_iff_count Nat.card_pos.ne']

end QGCT.Langlands.Arithmetic
