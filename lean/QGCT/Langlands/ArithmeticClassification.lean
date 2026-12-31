module

public import QGCT.Langlands.ArithmeticSpectra
public import QGCT.Langlands.ArithmeticObstruction

/-!
# Classification of recognition by cyclic tensor induction

Let `H` have order `n` and index `r` in a finite constant-field
Galois group. The induced affine L-series determines the original
complex representation up to isomorphism in every dimension exactly
when neither of the following holds.

* Both `r` and `n` are even and `n > 2`.
* Some prime divides `r` and its square divides `n`.

Every failure has a witness already in dimension `n`. Its labeled
induced matrices differ, its induced parameters are isomorphic, and
every local Euler determinant agrees. The criterion is independent of
the characteristic of the finite base field.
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

/-- A single period of the trace test determines all powered traces. -/
theorem sameReturnTraces_all {ρ σ : H →* GL W ℂ} (h : sameReturnTraces k p m ρ σ) (j : ℕ) :
    ((ρ (returnFrob k p m H) ^ (j / Nat.gcd H.index j)).val.trace) ^ Nat.gcd H.index j =
    ((σ (returnFrob k p m H) ^ (j / Nat.gcd H.index j)).val.trace) ^ Nat.gcd H.index j := by
  classical
  let : Fintype (Gal(Extension k p m / k) ⧸ H) := Fintype.ofFinite _
  let s := CosetSection.chosen H
  obtain ⟨U,hU⟩ := (induce_conjugate_iff k p m s s ρ σ).mpr h
  have he := congrArg (fun M : GL ((Gal(Extension k p m / k) ⧸ H) → W) ℂ => M.val.trace)
    (hU (frob k p m ^ j))
  rw [Units.val_mul, Units.val_mul, Matrix.trace_units_conj,
    induce_trace_power (frob_generates k p m), induce_trace_power (frob_generates k p m),
    map_pow, map_pow] at he
  exact he

/-- Uniform positive direction over every finite witness type. -/
theorem sameReturnTraces_iff_of_not_exceptional (hg : ¬ Exceptional H.index (Nat.card H))
    (ρ σ : H →* GL W ℂ) :
    sameReturnTraces k p m ρ σ ↔ ∃ U : GL W ℂ, ∀ g, U * ρ g * U⁻¹ = σ g := by
  refine ⟨fun h => ?_, sameReturnTraces_of_conjugate k p m⟩
  have hp (τ : H →* GL W ℂ) : τ (returnFrob k p m H) ^ Nat.card H = 1 := by
    rw [← map_pow, ← returnFrob_order k p m H, pow_orderOf_eq_one, map_one]
  have hm := index_mul_card k p m H
  have hi : H.index ≠ 0 := fun hi => NeZero.ne m (by rw [← hm, hi, zero_mul])
  rw [subgroup_conjugate_iff]
  exact isConj_of_powered_traces hi Nat.card_pos.ne' (hp ρ) (hp σ) hg
    (sameReturnTraces_all k p m h)

/-- Realization of every numerical obstruction in the subgroup order
as a fixed test dimension. -/
theorem exists_nonconjugate_sameReturnTraces_iff (D : Subgroup (Gal(Extension k p m / k))) :
    (∃ ρ σ : D →* GL (Fin (Nat.card D)) ℂ,
      (¬ ∃ U : GL (Fin (Nat.card D)) ℂ, ∀ g, U * ρ g * U⁻¹ = σ g) ∧
      sameReturnTraces k p m ρ σ) ↔ Exceptional D.index (Nat.card D) := by
  constructor
  · rintro ⟨ρ,σ,hne,h⟩
    by_contra hg
    exact hne ((sameReturnTraces_iff_of_not_exceptional k p m hg ρ σ).mp h)
  · intro he
    have hn : Nat.card D ≠ 0 := Nat.card_pos.ne'
    obtain ⟨A,B,h⟩ := exists_spectralWitness hn he
    refine ⟨returnParameter k p m (Units.ofPowEqOne A _ h.left hn) (Units.pow_ofPowEqOne _ _),
      returnParameter k p m (Units.ofPowEqOne B _ h.right hn) (Units.pow_ofPowEqOne _ _),
      ?_, ?_⟩
    · rw [subgroup_conjugate_iff, returnParameter_apply, returnParameter_apply]
      exact h.not_isConj hn
    · intro j _
      rw [returnParameter_apply, returnParameter_apply, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val]
      exact h.powered j

variable [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]

theorem affineL_induce_eq_iff_of_not_exceptional (hg : ¬ Exceptional H.index (Nat.card H))
    (s t : CosetSection H) (ρ σ : H →* GL W ℂ) :
    affineL (Nat.card k) (s.induce ρ (frob k p m)).val =
      affineL (Nat.card k) (t.induce σ (frob k p m)).val ↔
    ∃ U : GL W ℂ, ∀ g, U * ρ g * U⁻¹ = σ g :=
  (affineL_induce_eq_iff k p m s t ρ σ).trans
    (sameReturnTraces_iff_of_not_exceptional k p m hg ρ σ)

/-- Exact classification, with independent choices of the two sections. -/
theorem affineL_recognition_iff (s t : CosetSection H) :
    (∀ (d : ℕ) (ρ σ : H →* GL (Fin d) ℂ),
      affineL (Nat.card k) (s.induce ρ (frob k p m)).val =
        affineL (Nat.card k) (t.induce σ (frob k p m)).val →
      ∃ U : GL (Fin d) ℂ, ∀ g, U * ρ g * U⁻¹ = σ g) ↔
    ¬ Exceptional H.index (Nat.card H) := by
  constructor
  · intro h he
    obtain ⟨ρ,σ,hne,htr⟩ := (exists_nonconjugate_sameReturnTraces_iff k p m H).mpr he
    exact hne (h _ ρ σ ((affineL_induce_eq_iff k p m s t ρ σ).mpr htr))
  · exact fun hg _ ρ σ => (affineL_induce_eq_iff_of_not_exceptional k p m hg s t ρ σ).mp

/-- The same classification expressed using the actual product of
local L-factors, tested only in dimension `|H|`. -/
theorem euler_recognition_iff (s t : CosetSection H) :
    (∀ ρ σ : H →* GL (Fin (Nat.card H)) ℂ,
      (∏' P : Place k, (inverseFactor (s.induce ρ (localFrob k p m P)).val (degree P))⁻¹) =
        (∏' P : Place k, (inverseFactor (t.induce σ (localFrob k p m P)).val (degree P))⁻¹) →
      ∃ U : GL (Fin (Nat.card H)) ℂ, ∀ g, U * ρ g * U⁻¹ = σ g) ↔
    ¬ Exceptional H.index (Nat.card H) := by
  constructor
  · intro h he
    obtain ⟨ρ,σ,hne,htr⟩ := (exists_nonconjugate_sameReturnTraces_iff k p m H).mpr he
    exact hne (h ρ σ ((induce_euler_product_iff k p m s t ρ σ).mpr htr))
  · exact fun hg ρ σ h => (sameReturnTraces_iff_of_not_exceptional k p m hg ρ σ).mp
      ((induce_euler_product_iff k p m s t ρ σ).mp h)

/-- Failure is exhibited by one pair of nonisomorphic sources, valid for
all sections. Labeled equality of the induced homomorphisms remains
strictly stronger than simultaneous conjugacy in every such example. -/
theorem exists_induced_isomorphism_iff :
    (∃ ρ σ : H →* GL (Fin (Nat.card H)) ℂ,
      (¬ ∃ U : GL (Fin (Nat.card H)) ℂ, ∀ g, U * ρ g * U⁻¹ = σ g) ∧
      ∀ s t : CosetSection H, s.induce ρ ≠ t.induce σ ∧
        (∃ V : GL ((Gal(Extension k p m / k) ⧸ H) → Fin (Nat.card H)) ℂ,
          ∀ g, V * s.induce ρ g * V⁻¹ = t.induce σ g) ∧
        (∀ P : Place k,
          inverseFactor (s.induce ρ (localFrob k p m P)).val (degree P) =
            inverseFactor (t.induce σ (localFrob k p m P)).val (degree P))) ↔
    Exceptional H.index (Nat.card H) := by
  rw [← exists_nonconjugate_sameReturnTraces_iff k p m H]
  constructor
  · rintro ⟨ρ,σ,hne,h⟩
    let s := CosetSection.chosen H
    exact ⟨ρ,σ,hne,(induce_conjugate_iff k p m s s ρ σ).mp (h s s).2.1⟩
  · rintro ⟨ρ,σ,hne,h⟩
    refine ⟨ρ,σ,hne,fun s t => ⟨?_, (induce_conjugate_iff k p m s t ρ σ).mpr h,
      (induce_local_iff k p m s t ρ σ).mpr h⟩⟩
    intro he
    have heq := equal_of_induce_generator (frob_generates k p m) s t ρ σ
      (DFunLike.congr_fun he _)
    exact hne ⟨1, fun g => by rw [heq, one_mul, inv_one, mul_one]⟩

end QGCT.Langlands.Arithmetic
