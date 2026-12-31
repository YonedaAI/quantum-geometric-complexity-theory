module

public import QGCT.Langlands.ArithmeticInduction
public import QGCT.Langlands.ArithmeticFaithful
public import Mathlib.Data.Nat.ModEq

/-!
# What tensor induction retains

For a chosen section, equality of the induced homomorphisms is
equivalent to literal equality before induction. Simultaneous
conjugacy instead corresponds to equality of powered traces, of
all local Euler determinants, or of the reciprocal Euler product.
When the index and the subgroup order are coprime the powers can
be removed, so conjugacy after induction reflects conjugacy before it.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix FiniteField PowerSeries
open scoped PowerSeries.WithPiTopology

namespace QGCT.Langlands.Arithmetic

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (m : ℕ) [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    {W : Type*} [Fintype W] [DecidableEq W]

/-- The powered traces seen by tensor induction through one complete
period of the Galois group. -/
def sameReturnTraces (ρ σ : H →* GL W ℂ) : Prop :=
  ∀ j < m,
    ((ρ (returnFrob k p m H) ^ (j / Nat.gcd H.index j)).val.trace) ^ Nat.gcd H.index j =
    ((σ (returnFrob k p m H) ^ (j / Nat.gcd H.index j)).val.trace) ^ Nat.gcd H.index j

theorem subgroup_conjugate_iff (ρ σ : H →* GL W ℂ) :
    (∃ U : GL W ℂ, ∀ g, U * ρ g * U⁻¹ = σ g) ↔
      IsConj (ρ (returnFrob k p m H)) (σ (returnFrob k p m H)) := by
  rw [isConj_iff]
  refine exists_congr fun U => ⟨fun h => h _, fun h => ?_⟩
  have he : (MulAut.conj U).toMonoidHom.comp ρ = σ :=
    (MonoidHom.eq_iff_eq_on_generator (returnFrob_generates k p m) _ _).mpr h
  exact fun g => DFunLike.congr_fun he g

theorem sameReturnTraces_of_conjugate {ρ σ : H →* GL W ℂ}
    (h : ∃ U : GL W ℂ, ∀ g, U * ρ g * U⁻¹ = σ g) : sameReturnTraces k p m ρ σ := by
  obtain ⟨U,hU⟩ := isConj_iff.mp ((subgroup_conjugate_iff k p m ρ σ).mp h)
  intro j _
  rw [← hU, ← MulAut.conj_apply, ← map_pow (MulAut.conj U), MulAut.conj_apply,
    Units.val_mul, Units.val_mul, Matrix.trace_units_conj]

theorem index_mul_card (D : Subgroup (Gal(Extension k p m / k))) :
    D.index * Nat.card D = m := by
  rw [Subgroup.index_mul_card, ← orderOf_eq_card_of_forall_mem_zpowers (frob_generates k p m),
    frob_order]

/-- The coprime case admits a Frobenius power visiting every coset
while yielding any prescribed power of the subgroup generator. -/
theorem sameReturnTraces_iff_of_coprime (hc : Nat.Coprime H.index (Nat.card H))
    (ρ σ : H →* GL W ℂ) :
    sameReturnTraces k p m ρ σ ↔ ∃ U : GL W ℂ, ∀ g, U * ρ g * U⁻¹ = σ g := by
  refine ⟨fun h => ?_, sameReturnTraces_of_conjugate k p m⟩
  have hm := index_mul_card k p m H
  have hi : H.index ≠ 0 := fun hi => NeZero.ne m (by rw [← hm, hi, zero_mul])
  have hn : Nat.card H ≠ 0 := fun hn => NeZero.ne m (by rw [← hm, hn, mul_zero])
  have hp (τ : H →* GL W ℂ) : τ (returnFrob k p m H) ^ Nat.card H = 1 := by
    rw [← map_pow, ← returnFrob_order k p m H, pow_orderOf_eq_one, map_one]
  rw [subgroup_conjugate_iff, isConj_iff_traces hn (hp ρ) (hp σ)]
  intro j _
  let d := Nat.chineseRemainder hc 1 j
  have hd : d.val < m := (Nat.chineseRemainder_lt_mul hc 1 j hi hn).trans_eq hm
  have hg : Nat.gcd H.index d.val = 1 := by
    rw [Nat.gcd_comm, d.property.1.gcd_eq, Nat.gcd_one_left]
  have he := h d.val hd
  rwa [hg, Nat.div_one, pow_one, pow_one, pow_eq_pow_of_modEq d.property.2 (hp ρ),
    pow_eq_pow_of_modEq d.property.2 (hp σ)] at he

variable [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]

theorem induce_eq_iff (s : CosetSection H) (ρ σ : H →* GL W ℂ) :
    s.induce ρ = s.induce σ ↔ ρ = σ :=
  (induce_injective (W := W) (R := ℂ) (frob_generates k p m) s).eq_iff

theorem induce_conjugate_iff (s t : CosetSection H) (ρ σ : H →* GL W ℂ) :
    (∃ U : GL ((Gal(Extension k p m / k) ⧸ H) → W) ℂ,
      ∀ g, U * s.induce ρ g * U⁻¹ = t.induce σ g) ↔ sameReturnTraces k p m ρ σ := by
  rw [← affineL_eq_iff_conjugate]
  exact affineL_induce_eq_iff k p m s t ρ σ

theorem induce_local_iff (s t : CosetSection H) (ρ σ : H →* GL W ℂ) :
    (∀ P : Place k,
      inverseFactor (s.induce ρ (localFrob k p m P)).val (degree P) =
        inverseFactor (t.induce σ (localFrob k p m P)).val (degree P)) ↔
      sameReturnTraces k p m ρ σ := by
  rw [← affineL_eq_iff_local]
  exact affineL_induce_eq_iff k p m s t ρ σ

/-- Equality of the two unordered Euler products, expressed without
choosing a polynomial presentation of the answer. -/
theorem induce_euler_product_iff (s t : CosetSection H) (ρ σ : H →* GL W ℂ) :
    (∏' P : Place k, (inverseFactor (s.induce ρ (localFrob k p m P)).val (degree P))⁻¹) =
      (∏' P : Place k, (inverseFactor (t.induce σ (localFrob k p m P)).val (degree P))⁻¹) ↔
    sameReturnTraces k p m ρ σ := by
  rw [(affine_parameter_inverse_hasProd k p m (s.induce ρ)).tprod_eq,
    (affine_parameter_inverse_hasProd k p m (t.induce σ)).tprod_eq]
  exact affineL_induce_eq_iff k p m s t ρ σ

theorem affineL_induce_eq_iff_of_coprime (hc : Nat.Coprime H.index (Nat.card H))
    (s t : CosetSection H) (ρ σ : H →* GL W ℂ) :
    affineL (Nat.card k) (s.induce ρ (frob k p m)).val =
      affineL (Nat.card k) (t.induce σ (frob k p m)).val ↔
    ∃ U : GL W ℂ, ∀ g, U * ρ g * U⁻¹ = σ g :=
  (affineL_induce_eq_iff k p m s t ρ σ).trans (sameReturnTraces_iff_of_coprime k p m hc ρ σ)

end QGCT.Langlands.Arithmetic
