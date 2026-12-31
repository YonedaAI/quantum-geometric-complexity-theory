module

public import QGCT.Cycles.ProfileMoments
public import QGCT.Langlands.ArithmeticSinglePlace

/-!
# One binary pool measures simultaneous Frobenius conjugacy

Use Profiles.linear_price on tables f g first. The resulting pool,
baseline and rows are independent of the finite extension, the coset
section, the place, the probes, and the coefficient field used for
the price. The matrices being conjugated have complex coefficients.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Profiles

open Marking
variable {I K : Type*}

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable [Fintype I] [DecidableEq I] {f g : I → α → Bool} {d : ℕ}
    {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

theorem balanced_iff_frob (f g : I → α → Bool) (T : Finset α) :
    Balanced (tables f g) T ↔ SimultaneousFrob h s f g T :=
  (simultaneousFrob_iff_match h s f g T).symm

theorem balanced_iff_L (hd : Fintype.card I < 2^d) (f g : I → α → Bool) (S : Set α) :
    Balanced (tables f g) S ↔
      ∀ T : Finset α, (T:Set α) ⊆ S → T.card ≤ d → wireL h s f T=wireL h t g T := by
  simp only [wireL_eq_iff_moment,balanced_iff_moments hd]

theorem balanced_iff_odd (hd : Fintype.card I < 2^d) {P : Place k} (hp : Odd (degree P))
    (f g : I → α → Bool) (S : Set α) :
    Balanced (tables f g) S ↔ ∀ T : Finset α, (T:Set α) ⊆ S → T.card ≤ d →
      coeff (degree P) (probeFactor h s (parityProbe f T) P) =
        coeff (degree P) (probeFactor h t (parityProbe g T) P) := by
  simp only [← probeFactor_eq_iff_coeff,probeFactor_odd_iff h s t _ _ hp]
  exact balanced_iff_L h s t hd f g S

variable {R J : Type*} [Fintype R] [DecidableEq R] [Field K] {b : ℕ}
    {E : BinaryPool α R J}

theorem frob_price (he : Realizes K E b (differs (tables f g))) (T : Finset α) :
    IsLeast (ranks K E T) (b + if SimultaneousFrob h s f g T then 0 else 1) := by
  simpa only [differs,balanced_iff_frob h s,ite_not] using he T

theorem global_price (he : Realizes K E b (differs (tables f g)))
    (hd : Fintype.card I < 2^d) (S : Set α) :
    IsLeast (ranks K E S) (b + if ∀ T : Finset α, (T:Set α) ⊆ S → T.card ≤ d →
      wireL h s f T=wireL h t g T then 0 else 1) := by
  simpa only [differs,balanced_iff_L h s t hd,ite_not] using he S

theorem local_price (he : Realizes K E b (differs (tables f g)))
    (hd : Fintype.card I < 2^d) {P : Place k} (hp : Odd (degree P)) (S : Set α) :
    IsLeast (ranks K E S) (b + if ∀ T : Finset α, (T:Set α) ⊆ S → T.card ≤ d →
      coeff (degree P) (probeFactor h s (parityProbe f T) P) =
        coeff (degree P) (probeFactor h t (parityProbe g T) P) then 0 else 1) := by
  simpa only [differs,balanced_iff_odd h s t hd hp,ite_not] using he S

end Profiles

end Switching

end QGCT.Cycles
