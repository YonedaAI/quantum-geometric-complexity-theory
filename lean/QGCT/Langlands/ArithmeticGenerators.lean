module

public import QGCT.Langlands.ArithmeticRestriction

/-!
# Generating parity tests by matrix multiplication

One signed Frobenius matrix per labeled wire and one untwisted
Frobenius suffice. If a common invertible linear map conjugates these
matrices, the same map intertwines all induced parity probes of those
wires. The conjugator need not preserve copying.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

open Matrix

variable {W L : Type*}

theorem phaseSign_eq_iff {a b : Bool} : phaseSign a = phaseSign b ↔ a = b := by
  cases a <;> cases b <;> norm_num [phaseSign]

theorem parityProbe_insert [DecidableEq L] (f : W → L → Bool) {S : Finset L} {i : L}
    (hi : i ∉ S) : parityProbe f (insert i S) = (fun x => f x i ^^ parityProbe f S x) := by
  funext x
  apply phaseSign_eq_iff.mp
  rw [phaseSign_parityProbe, phaseSign_xor, phaseSign_parityProbe, walsh, prod_insert hi]
  rfl

theorem parityProbe_empty (f : W → L → Bool) : parityProbe f ∅ = (fun _ => false) := by
  funext x
  apply phaseSign_eq_iff.mp
  simp [walsh,phaseSign_parityProbe]
  rfl

variable [Fintype W] [DecidableEq W]
    {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    (h : 2 ∣ Nat.card H)

theorem probeParameter_xor (f g : W → Bool) (a : H) :
    probeParameter h (fun x => f x ^^ g x) a = probeParameter h f a * probeParameter h g a := by
  classical
  obtain ⟨n,_,rfl⟩ := mem_image.mp
    (mem_zpowers_iff_mem_range_orderOf.mp (returnFrob_generates k p m a))
  apply Units.ext
  rw [Units.val_mul, probeParameter_power, probeParameter_power, probeParameter_power,
    diagonal_mul_diagonal]
  simp only [phaseSign_xor, mul_pow]

variable [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (s t : CosetSection H)

local notation "Q" => Gal(Extension k p m / k) ⧸ H

theorem induce_probe_xor (f g : W → Bool) (γ : Gal(Extension k p m / k)) :
    s.induce (probeParameter h (fun x => f x ^^ g x)) γ =
      tensorGL (fun i => probeParameter h f (s.transition γ i)) *
        s.induce (probeParameter h g) γ := by
  apply Units.ext
  rw [Units.val_mul, tensorGL_val, CosetSection.induce, CosetSection.induce,
    TensorDatum.tensorInduction_val, TensorDatum.tensorInduction_val, twistedTensor_mul, mul_one]
  simp only [CosetSection.datum, probeParameter_xor, Units.val_mul, Equiv.Perm.one_apply]

/-- The induced signed Frobenius matrix in the ordered tensor basis. -/
def probeFrob (f : W → Bool) : GL (Q → W) ℂ :=
  s.induce (probeParameter h f) (frob k p m)

theorem probeFrob_xor (f g : W → Bool) :
    probeFrob h s (fun x => f x ^^ g x) =
      probeFrob h s f * (probeFrob h s (fun _ : W => false))⁻¹ * probeFrob h s g := by
  have hh := induce_probe_xor h s f (fun _ => false) (frob k p m)
  simp only [Bool.xor_false] at hh
  unfold probeFrob
  rw [induce_probe_xor, hh, mul_inv_cancel_right]

/-- Simultaneous GL conjugacy on one marked set. The untwisted
Frobenius is included among the generators. -/
def JointConjugate (f g : W → L → Bool) (S : Finset L) : Prop :=
  ∃ U : GL (Q → W) ℂ,
    U * probeFrob h s (fun _ : W => false) * U⁻¹ = probeFrob h t (fun _ : W => false) ∧
    ∀ i ∈ S, U * probeFrob h s (fun x => f x i) * U⁻¹ = probeFrob h t (fun x => g x i)

theorem conjugate_parities (f g : W → L → Bool) (U : GL (Q → W) ℂ)
    (h₀ : U * probeFrob h s (fun _ : W => false) * U⁻¹ = probeFrob h t (fun _ : W => false))
    (S : Finset L)
    (hi : ∀ i ∈ S, U * probeFrob h s (fun x => f x i) * U⁻¹ = probeFrob h t (fun x => g x i)) :
    U * probeFrob h s (parityProbe f S) * U⁻¹ = probeFrob h t (parityProbe g S) := by
  classical
  induction S using Finset.induction_on with
  | empty => rwa [parityProbe_empty, parityProbe_empty]
  | @insert i S hn ih =>
    have h1 := hi i (mem_insert_self _ _)
    have h2 := ih (fun j hj => hi j (mem_insert_of_mem hj))
    rw [parityProbe_insert f hn, parityProbe_insert g hn, probeFrob_xor h s,
      probeFrob_xor h t, ← h1, ← h₀, ← h2]
    group

theorem JointConjugate.wireL_eq {f g : W → L → Bool} {S : Finset L}
    (hh : JointConjugate h s t f g S) :
    wireL h s f S = wireL h t g S := by
  obtain ⟨U,h₀,hi⟩ := hh
  rw [wireL, wireL, probeL_eq_iff_conjugate]
  exact ⟨U, (conjugate_iff_frob k p m _ _ _).mpr (conjugate_parities h s t f g U h₀ S hi)⟩

end QGCT.Langlands.Arithmetic
