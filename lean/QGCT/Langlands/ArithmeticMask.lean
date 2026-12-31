module

public import QGCT.Langlands.ArithmeticSlice
public import QGCT.BooleanSemantics.ProfileDensity

/-!
# Many balanced predicate collisions after tensor induction

The same functions work over every finite base field, in every
constant extension with even return order, and for every coset section.
The literal induced Frobenius matrices still separate the predicates.
A change of basis erases this distinction even simultaneously for all
Boolean tests on one marked set.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

open Matrix Cslib Cslib.Circuits QGCT.BooleanSemantics
open Cslib.Circuits.Boolean (interpretation)

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

theorem equal_of_probe_frob {W : Type*} [Fintype W] [DecidableEq W] {f g : W → Bool}
    (he : s.induce (probeParameter h f) (frob k p m) =
      t.induce (probeParameter h g) (frob k p m)) : f = g := by
  have hp := equal_of_induce_generator (frob_generates k p m) s t _ _ he
  have hm := DFunLike.congr_fun hp (returnFrob k p m H)
  rw [probeParameter_return, probeParameter_return] at hm
  funext x
  have hx := congrArg (fun U : GL W ℂ => U.val x x) hm
  cases hf : f x <;> cases hg : g x <;> first | rfl | norm_num [Phase.matrix, hf, hg] at hx

variable {n : ℕ}

/-- The data being compared keep the local and global comparisons
separate from literal equality of the induced matrices. -/
structure MaskArithmeticData (f g : BooleanFunction n) (d : ℕ) : Prop where
  distinct : s.induce (probeParameter h f) (frob k p m) ≠
    t.induce (probeParameter h g) (frob k p m)
  local_eq : LocalAgreement h s t (graphRow f) (graphRow g) (d + 1)
  global_eq : InputAgreement h s t f g d
  transport : WireTransport h s (graphRow f) (graphRow g) (d + 1)

theorem maskArithmeticData_of_slices {f g : BooleanFunction n} {d : ℕ} (hne : f ≠ g)
    (he : ∀ S, S.card ≤ d → SameSlices S f g) : MaskArithmeticData h s t f g d :=
  ⟨fun ht => hne (equal_of_probe_frob h s t ht), (sameSlices_iff_local h s t f g d).mp he,
    (inputAgreement_iff_sameSlices h s t f g d).mpr he,
    (sameSlices_iff_transport h s f g d).mp he⟩

universe u

/-- The quantifiers over the finite field and over the return subgroup
are inside the set being counted. -/
def UniformMaskMatch (f g : BooleanFunction n) (d : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Fintype K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]
    (r : ℕ) [NeZero r] (D : Subgroup (Gal(Extension K ℓ r / K)))
    [Fintype (Gal(Extension K ℓ r / K) ⧸ D)] [DecidableEq (Gal(Extension K ℓ r / K) ⧸ D)]
    (hd : 2 ∣ Nat.card D) (a b : CosetSection D), MaskArithmeticData hd a b f g d

theorem uniform_mask_match {f g : BooleanFunction n} (hne : f ≠ g) (d : ℕ) :
    UniformMaskMatch.{u} (maskParity f (d + 1)) (maskParity g (d + 1)) d := by
  intro K _ _ ℓ _ _ r _ D _ _ hd a b
  exact maskArithmeticData_of_slices hd a b (fun hh => hne (maskParity_injective _ hh))
    (fun _ hs => maskParity_sameSlices f g (Nat.lt_succ_of_le hs))

/-- Exponentially costly balanced functions in the same arithmetic
comparison class as a parity of cost at most `4*d`. The numerical
bounds imply a strict gap whenever `4*d < 2^n/(4*n)`. -/
theorem many_indistinguishable_induced (hn : 8 ≤ n) (d : ℕ) :
    ∃ f : BooleanFunction (n + (d + 1)), IsBalancedTable f ∧
      complexity interpretation (single f) ≤ 4 * d ∧
      2 ^ (2 ^ n) - 2 ^ (3 * 2 ^ (n - 2)) ≤
        {g : BooleanFunction (n + (d + 1)) | IsBalancedTable g ∧
          UniformMaskMatch.{u} f g d ∧
          2 ^ n / (4 * n) ≤ complexity interpretation (single g)}.ncard := by
  have hpos : 4 * n ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  let z : BooleanFunction n := fun _ => false
  refine ⟨maskParity z (d+1), maskParity_balanced _ _, easy_mask_complexity n d, ?_⟩
  have hc := hardBases_card hn
  rw [← Set.ncard_image_of_injective _ (maskParity_injective (n := n) (d + 1))] at hc
  apply hc.trans
  apply Set.ncard_mono
  rintro _ ⟨g, hg, rfl⟩
  have hnz : z ≠ g := by
    rintro rfl
    have hle : 1 ≤ 2 ^ n / (4 * n) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
    have hl := hardBases_mask_lower hg 1
    have hu : complexity interpretation (single (maskParity z 1)) ≤ 0 := easy_mask_complexity n 0
    omega
  exact ⟨maskParity_balanced _ _, uniform_mask_match hnz d, hardBases_mask_lower hg _⟩

theorem slicePrice_of_inputAgreement {P : Price n} {d : ℕ}
    (hp : ∀ f g : BooleanFunction n,
      InputAgreement h s t f g d → P.value {f} = P.value {g}) : SlicePrice P d :=
  fun f g he => hp f g ((inputAgreement_iff_sameSlices h s t f g d).mpr he)

end QGCT.Langlands.Arithmetic
