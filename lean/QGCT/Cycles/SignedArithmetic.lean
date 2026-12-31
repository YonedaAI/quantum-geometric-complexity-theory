module

public import QGCT.Cycles.SignedThreshold
public import QGCT.Cycles.ProfileArithmetic

/-!
# Exact dimension bounds for visibility through simultaneous Frobenius conjugacy

The size parameter n is the number of base rows. For quotient index r
the induced complex matrices have n^r rows. The criterion is independent
of the finite field, the extension and the chosen even-order subgroup.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Signed

open Profiles

variable {I : Type*} [Fintype α] [DecidableEq α]

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {d : ℕ}
    {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

variable {M : Set α → Prop} {n : ℕ}

def FrobPresents (M : Set α → Prop) (n : ℕ) :=
  ∃ f g : Fin n → α → Bool, ∀ T : Finset α, M T ↔ ¬ SimultaneousFrob h s f g T

def PlacePresents (P : Place k) (M : Set α → Prop) (n d : ℕ) :=
  ∃ f g : Fin n → α → Bool, ∀ S, M S ↔
    ∃ T : Finset α, (T:Set α) ⊆ S ∧ T.card ≤ d ∧
      coeff (degree P) (probeFactor h s (parityProbe f T) P) ≠
        coeff (degree P) (probeFactor h t (parityProbe g T) P)

omit [DecidableEq α] in
theorem frob_iff : FrobPresents h s M n ↔ Presents M n := by
  constructor
  · rintro ⟨f,g,hfg⟩
    refine ⟨f,g,?_⟩
    funext S
    have he := hfg S.toFinset
    rw [← balanced_iff_frob,Set.coe_toFinset] at he
    exact propext he.symm
  rintro ⟨f,g,rfl⟩
  exact ⟨f,g,fun T => not_congr (balanced_iff_frob h s f g T)⟩

omit [Fintype α] [DecidableEq α] in
theorem place_iff {P : Place k} (hp : Odd (degree P)) (hd : n<2^d) :
    PlacePresents h s t P M n d ↔ Presents M n := by
  have hs : Fintype.card (Fin n)<2^d := by simpa using hd
  have he (f g : Fin n → α → Bool) (S : Set α) :
      differs (tables f g) S ↔ ∃ T : Finset α, (T:Set α) ⊆ S ∧ T.card ≤ d ∧
        coeff (degree P) (probeFactor h s (parityProbe f T) P) ≠
          coeff (degree P) (probeFactor h t (parityProbe g T) P) := by
    rw [differs,balanced_iff_odd h s t hs hp]
    push Not
    rfl
  constructor
  · rintro ⟨f,g,hfg⟩
    exact ⟨f,g,funext fun S => propext ((he f g S).trans (hfg S).symm)⟩
  rintro ⟨f,g,rfl⟩
  exact ⟨f,g,he f g⟩

theorem frob_dimension : FrobPresents h s M n ↔
    ∃ c : Weights α, c ∅=0 ∧ Generates c M ∧ mass (transform c) ≤ 2*(n : ℤ) := by
  rw [frob_iff,presents_iff]

theorem frob_universality : (∃ n, FrobPresents h s M n) ↔ Monotone M ∧ ¬M ∅ := by
  simp only [frob_iff]
  exact universality

theorem frob_omissions {R : Finset α} (hm : 2≤Fintype.card α) (hr : R.Nonempty) :
    FrobPresents h s (Codim.covers R) n ↔ Codim.volume (Fintype.card α) R.card ≤ 2*n := by
  rw [frob_iff,Codim.exact_iff hm hr]

theorem frob_threshold (hm : 2≤Fintype.card α) :
    FrobPresents h s (threshold α (Fintype.card α-1)) n ↔
      Fintype.card α * (Fintype.card α-1).choose (Fintype.card α/2) ≤ 2*n := by
  rw [frob_iff,threshold_exact hm]

end Signed

end Switching

end QGCT.Cycles
