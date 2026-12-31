module

public import QGCT.Langlands.ArithmeticObstruction
public import QGCT.Langlands.ArithmeticWalsh

/-!
# Verifier probes on a cyclic subgroup

Any subgroup of even order admits a verifier phase as the image of
its return Frobenius. For any coset section, the induced Euler product
has first coefficient equal to the base cardinality times the trace of
the verifier phase. The coefficient, the full L-series, every local
determinant together, and the acceptance count all carry equivalent
information on this family.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix FiniteField PowerSeries Finset
open scoped PowerSeries.WithPiTopology

namespace QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    {W : Type*} [Fintype W] [DecidableEq W]

/-- A sign can be prescribed on the subgroup generator when the
subgroup order is even. -/
def probeParameter (h : 2 ∣ Nat.card H) (f : W → Bool) : H →* GL W ℂ :=
  returnParameter k p m (phaseUnit f) (orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one (phaseUnit_sq f)).trans h))

@[simp] theorem probeParameter_return (h : 2 ∣ Nat.card H) (f : W → Bool) :
    probeParameter h f (returnFrob k p m H) = phaseUnit f := by
  rw [probeParameter, returnParameter_apply]

variable [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

/-- The induced L-series of a Boolean probe. -/
def probeL (f : W → Bool) : PowerSeries ℂ :=
  affineL (Nat.card k) (s.induce (probeParameter h f) (frob k p m)).val

/-- The unexpanded local denominator. -/
def probeFactor (f : W → Bool) (P : Place k) : PowerSeries ℂ :=
  inverseFactor (s.induce (probeParameter h f) (localFrob k p m P)).val (degree P)

theorem probe_hasProd (f : W → Bool) :
    HasProd (fun P : Place k => (probeFactor h s f P)⁻¹) (probeL h s f) :=
  affine_parameter_inverse_hasProd k p m _

theorem probe_euler_product (f : W → Bool) :
    (∏' P : Place k, (probeFactor h s f P)⁻¹) = probeL h s f :=
  (probe_hasProd h s f).tprod_eq

@[simp] theorem coeff_one_probeL (f : W → Bool) :
    coeff 1 (probeL h s f) = (Nat.card k : ℂ) * (Phase.matrix f).trace := by
  rw [probeL, coeff_one_induce, probeParameter_return, phaseUnit_val]

theorem probeL_eq_iff_count (f g : W → Bool) :
    probeL h s f = probeL h t g ↔ Phase.count f = Phase.count g :=
  affineL_induce_eq_iff_count k p m s t _ _ (probeParameter_return h f) (probeParameter_return h g)

theorem probeL_eq_iff_coeff (f g : W → Bool) :
    probeL h s f = probeL h t g ↔ coeff 1 (probeL h s f) = coeff 1 (probeL h t g) := by
  refine ⟨fun he => congrArg _ he, fun he => (probeL_eq_iff_count h s t f g).mpr ?_⟩
  rw [coeff_one_probeL, coeff_one_probeL, Phase.trace_eq, Phase.trace_eq] at he
  have ht := mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card k : ℂ) ≠ 0) he
  exact Nat.cast_injective (R := ℂ)
    (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (sub_right_inj.mp ht))

theorem probeL_eq_iff_local (f g : W → Bool) :
    probeL h s f = probeL h t g ↔ ∀ P : Place k, probeFactor h s f P = probeFactor h t g P :=
  affineL_eq_iff_local k p m _ _

theorem probeL_eq_iff_conjugate (f g : W → Bool) :
    probeL h s f = probeL h t g ↔ ∃ U : GL ((Gal(Extension k p m / k) ⧸ H) → W) ℂ,
      ∀ g₀, U * s.induce (probeParameter h f) g₀ * U⁻¹ = t.induce (probeParameter h g) g₀ :=
  affineL_eq_iff_conjugate k p m _ _

end QGCT.Langlands.Arithmetic
