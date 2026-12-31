module

public import QGCT.Langlands.ArithmeticWires

/-!
# Simultaneous transport of all tests on a marked set

One permutation of witness rows gives a single tensor power of a
permutation matrix. It conjugates all induced Galois elements for every
Boolean function of the marked wires, and preserves the copying tensor
on the induced space. Conversely a common intertwiner forces agreement
of the parity L-series.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

variable {W L : Type*} [Fintype W] [DecidableEq W]

theorem tensor_permutation_preservesCopy (I : Type*) [Fintype I] [DecidableEq I]
    (e : Equiv.Perm W) :
    PreservesCopy (tensorGL (fun _ : I => basisPerm ℂ e)).val := by
  have he : (tensorGL (fun _ : I => basisPerm ℂ e)).val =
      basisMap ℂ (fun x : I → W => fun i => e (x i)) := by
    ext x y
    rw [tensorGL_val, twistedTensor_apply, basisMap_apply]
    simp only [basisPerm_val, basisMap_apply, Equiv.Perm.one_apply, prod_ite_zero, prod_const_one,
      mem_univ, forall_const, funext_iff]
  rw [he]
  exact preservesCopy_basisMap _

theorem phaseUnit_intertwine {f g : W → Bool} (e : Equiv.Perm W) (he : ∀ x, f x = g (e x)) :
    basisPerm ℂ e * phaseUnit f = phaseUnit g * basisPerm ℂ e := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, phaseUnit_val, phaseUnit_val, basisPerm_val, Phase.matrix,
    Phase.matrix]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, basisMap_apply]
  by_cases hij : i = e j
  · subst i
    rw [he]
    simp
  · simp [hij]

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))} (h : 2 ∣ Nat.card H)

theorem probeParameter_intertwine {f g : W → Bool} (e : Equiv.Perm W)
    (he : ∀ x, f x = g (e x)) (a : H) :
    basisPerm ℂ e * probeParameter h f a = probeParameter h g a * basisPerm ℂ e := by
  have hc : (MulAut.conj (basisPerm ℂ e)).toMonoidHom.comp (probeParameter h f) =
      probeParameter h g := by
    rw [MonoidHom.eq_iff_eq_on_generator (returnFrob_generates k p m)]
    change basisPerm ℂ e * probeParameter h f (returnFrob k p m H) * (basisPerm ℂ e)⁻¹ = _
    rw [probeParameter_return, probeParameter_return, phaseUnit_intertwine e he,
      mul_inv_cancel_right]
  rw [← hc]
  change _ = (basisPerm ℂ e * probeParameter h f a * (basisPerm ℂ e)⁻¹) * basisPerm ℂ e
  rw [inv_mul_cancel_right]

variable [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (s : CosetSection H)

theorem induced_probe_transport {f g : W → Bool} (e : Equiv.Perm W)
    (he : ∀ x, f x = g (e x)) (γ : Gal(Extension k p m / k)) :
    let U := tensorGL (fun _ : Gal(Extension k p m / k) ⧸ H => basisPerm ℂ e)
    U * s.induce (probeParameter h f) γ * U⁻¹ = s.induce (probeParameter h g) γ := by
  intro U
  have hi := (s.datum (probeParameter h f)).tensorInduction_intertwines
    (s.datum (probeParameter h g)) (fun _ => basisPerm ℂ e)
    (fun a i => congrArg Units.val (probeParameter_intertwine h e he (s.transition a i))) γ
  have hh : U * s.induce (probeParameter h f) γ = s.induce (probeParameter h g) γ * U :=
    Units.ext hi
  rw [hh, mul_inv_cancel_right]

/-- The test reads only the indicated labels. -/
def Reads (S : Finset L) (a : (L → Bool) → Bool) : Prop :=
  ∀ x y : L → Bool, (∀ i ∈ S, x i = y i) → a x = a y

theorem reads_parity (S : Finset L) : Reads S (parityProbe id S) := by
  intro x y hxy
  have he : walsh x S = walsh y S := prod_congr rfl fun i hi => congrArg phaseSign (hxy i hi)
  simp only [parityProbe, id_eq, he]

/-- The conjugator may depend on the marked set, but is independent of
both the Boolean test and the Galois element. -/
def WireTransport (f g : W → L → Bool) (d : ℕ) : Prop :=
  ∀ S : Finset L, S.card ≤ d →
    ∃ U : GL ((Gal(Extension k p m / k) ⧸ H) → W) ℂ, PreservesCopy U.val ∧
      ∀ a : (L → Bool) → Bool, Reads S a → ∀ γ,
        U * s.induce (probeParameter h (a ∘ f)) γ * U⁻¹ =
          s.induce (probeParameter h (a ∘ g)) γ

theorem wireAgreement_iff_transport (f g : W → L → Bool) (d : ℕ) :
    WireAgreement h s s f g d ↔ WireTransport h s f g d := by
  constructor
  · intro hh S hS
    obtain ⟨e,he⟩ := (wireAgreement_iff_markedMatch h s s f g d).mp hh S hS
    exact ⟨_, tensor_permutation_preservesCopy _ e, fun a ha γ =>
      induced_probe_transport h s e (fun x => ha _ _ (he x)) γ⟩
  · intro hh S hS
    obtain ⟨U,_,hU⟩ := hh S hS
    have hp (u : W → L → Bool) : parityProbe id S ∘ u = parityProbe u S := rfl
    have hh := hU _ (reads_parity S)
    rw [hp, hp] at hh
    rw [wireL, wireL, probeL_eq_iff_conjugate]
    exact ⟨U,hh⟩

end QGCT.Langlands.Arithmetic
