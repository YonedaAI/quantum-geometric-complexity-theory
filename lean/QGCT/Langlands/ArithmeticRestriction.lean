module

public import QGCT.Langlands.ArithmeticConstantRows
public import QGCT.Langlands.ArithmeticWireTransport

/-!
# Restriction of arbitrary copy-preserving induced intertwiners

Every such intertwiner is a permutation of tensor rows. Its restriction
to the constant rows gives a permutation of the original inputs that
transports the predicate. This restriction works simultaneously for a
whole collection of tests whenever the intertwiner does.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

open Matrix

variable {I W : Type*} [Fintype W] [DecidableEq W]

theorem basisPerm_diagonal {A B : GL W ℂ} (e : Equiv.Perm W)
    (he : basisPerm ℂ e * A * (basisPerm ℂ e)⁻¹ = B) (x : W) :
    A.val x x = B.val (e x) (e x) := by
  have hh : basisPerm ℂ e * A = B * basisPerm ℂ e := by rw [← he,inv_mul_cancel_right]
  have ht := congrArg (fun U : GL W ℂ => U.val (e x) x) hh
  rw [Units.val_mul, Units.val_mul, basisPerm_val, mul_basisMap_apply, Matrix.mul_apply] at ht
  simpa only [basisMap_apply, e.injective.eq_iff, ite_mul, one_mul, zero_mul, sum_ite_eq,
    mem_univ, ite_true] using ht

/-- Read a chosen output block after identifying the input blocks. -/
def constantPart (i : I) (π : Equiv.Perm (I → W)) (x : W) : W := π (fun _ => x) i

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

local notation "Q" => Gal(Extension k p m / k) ⧸ H

/-- A permutation conjugating the signed Frobenius matrices sends
constant tensor rows to constant tensor rows, with the same signs. -/
theorem induced_constantPart {f g : W → Bool} (π : Equiv.Perm (Q → W))
    (he : basisPerm ℂ π * s.induce (probeParameter h f) (frob k p m) * (basisPerm ℂ π)⁻¹ =
      t.induce (probeParameter h g) (frob k p m)) (i : Q) (x : W) :
    π (fun _ => x) = (fun _ => constantPart i π x) ∧ f x = g (constantPart i π x) := by
  have hh := basisPerm_diagonal π he (fun _ => x)
  rw [induced_constant_diagonal] at hh
  obtain ⟨w,hw⟩ := (induced_diagonal_ne_zero_iff h t g (π (fun _ => x))).mp
    (by rw [← hh]; cases f x <;> simp [phaseSign])
  rw [hw, induced_constant_diagonal] at hh
  have hi : constantPart i π x = w := congrFun hw i
  rw [hi]
  refine ⟨hw,?_⟩
  cases hf : f x <;> cases hg : g w <;> first | rfl | norm_num [phaseSign,hf,hg] at hh

theorem induced_restriction {f g : W → Bool} (π : Equiv.Perm (Q → W))
    (he : basisPerm ℂ π * s.induce (probeParameter h f) (frob k p m) * (basisPerm ℂ π)⁻¹ =
      t.induce (probeParameter h g) (frob k p m)) :
    ∃ e : Equiv.Perm W, (∀ x, π (fun _ => x) = fun _ => e x) ∧ ∀ x, f x = g (e x) := by
  let i : Q := QuotientGroup.mk 1
  have hc := induced_constantPart h s t π he i
  have hi : Function.Injective (constantPart i π) := by
    intro x y hxy
    have heq : π (fun _ => x) = π (fun _ => y) := by rw [(hc x).1,(hc y).1,hxy]
    exact congrFun (π.injective heq) i
  exact ⟨Equiv.ofBijective _ hi.bijective_of_finite, fun x => (hc x).1, fun x => (hc x).2⟩

/-- No tensor product form of the intertwiner is assumed. -/
theorem induced_copy_restriction {f g : W → Bool} (U : GL (Q → W) ℂ)
    (hc : PreservesCopy U.val)
    (he : U * s.induce (probeParameter h f) (frob k p m) * U⁻¹ =
      t.induce (probeParameter h g) (frob k p m)) :
    ∃ (π : Equiv.Perm (Q → W)) (e : Equiv.Perm W), U = basisPerm ℂ π ∧
      (∀ x, π (fun _ => x) = fun _ => e x) ∧ ∀ x, f x = g (e x) := by
  obtain ⟨π,rfl,_⟩ := (preservesCopy_iff_basisPerm U).mp hc
  obtain ⟨e,he⟩ := induced_restriction h s t π he
  exact ⟨π,e,rfl,he⟩

/-- A single conjugator for several Frobenius tests induces a single
matching of all the original predicates. -/
theorem induced_joint_restriction {L : Type*} {f g : W → L → Bool}
    (U : GL (Q → W) ℂ) (hc : PreservesCopy U.val)
    (he : ∀ i, U * s.induce (probeParameter h (fun x => f x i)) (frob k p m) * U⁻¹ =
      t.induce (probeParameter h (fun x => g x i)) (frob k p m)) :
    ∃ e : Equiv.Perm W, ∀ x, f x = g (e x) := by
  obtain ⟨π,rfl,_⟩ := (preservesCopy_iff_basisPerm U).mp hc
  cases isEmpty_or_nonempty L with
  | inl he => exact ⟨Equiv.refl _,fun _ => funext fun i => isEmptyElim i⟩
  | inr hl =>
    obtain ⟨e,he',_⟩ := induced_restriction h s t π (he hl.some)
    refine ⟨e, fun x => funext fun i => ?_⟩
    have hh := (induced_constantPart h s t π (he i) (QuotientGroup.mk 1) x).2
    rwa [constantPart,he'] at hh

end QGCT.Langlands.Arithmetic
