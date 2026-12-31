module

public import QGCT.Gap.TourEstimate
public import QGCT.Gap.CutRealize

/-!
# Four-thirds lower bounds for directed Hamiltonicity

For every r < 4/3 the conclusions hold eventually. The finite
values in TourCount and TourEstimate give the corresponding
finite versions via the same Credit lemmas.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Tour

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {q d : ℕ} {J : Finset (Fin k)} {r : ℝ}

open Filter Branch

theorem eventually_credit (hr : r < 4/3) :
    ∀ᶠ m : ℕ in atTop, Credit (directedHamiltonian m) (r*(m:ℝ)^2) :=
  eventually_atTop.mpr (eventual hr)

theorem ratio (hr : r < 4/3) :
    ∀ᶠ m : ℕ in atTop, r ≤ maximumPrice {directedHamiltonian m}/(m:ℝ)^2 := by
  filter_upwards [eventually_credit hr,eventually_ge_atTop 1] with m hm hp
  exact (le_div_iff₀ (by positivity)).mpr hm.price

theorem restored (hr : r < 4/3) :
    ∀ᶠ m : ℕ in atTop, ∀ (N : ℕ) (Z : Multiset (Pool (m*m))) (c : ℕ),
      Run (binRules (m*m)) (N • {∅} + Z) (N • {{directedHamiltonian m}} + Z) c →
      (N:ℝ)*(r*(m:ℝ)^2) ≤ c := by
  filter_upwards [eventually_credit hr] with m hm
  exact fun _ _ _ h => hm.restored h

theorem rank (hr : r < 4/3) (K : Type*) [DivisionRing K] :
    ∀ᶠ m : ℕ in atTop, ∃ (b : ℕ) (_ : 0 < b) (Ω : Type) (_ : Fintype Ω)
      (V : BooleanFunction (m*m) → Submodule K (Ω → K)),
      let d := fun S => Module.finrank K (LinearRank.Subspaces.total V S)
      b*(r*(m:ℝ)^2) ≤ Fintype.card Ω ∧ d (inputs (m*m)) = 0 ∧
      d {directedHamiltonian m} = Fintype.card Ω ∧
      ∀ (S : Pool (m*m)) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction (m*m)),
        (∀ i, v i ∈ S) → d (insert (applyGate o v) S) ≤ d S + b*binary o := by
  filter_upwards [eventually_credit hr] with m hm
  exact hm.rank K

theorem adversary (hp : 0 < r) (hr : r < 4/3) :
    ∀ᶠ m : ℕ in atTop, ∀ {I : Type} [Fintype I] (o : I → Op)
      (v : ∀ j, Fin (signature.Arity (o j)) → BooleanFunction (m*m))
      (w : I → ℝ), (∀ j, 0 ≤ w j) →
      ∃ A, Separates A (directedHamiltonian m) ∧
        (r*(m:ℝ)^2) * violationWeight A o v w ≤ Cover.weight o w := by
  filter_upwards [eventually_credit hr,eventually_ge_atTop 1] with m hm h
  exact fun {_} [_] o v w hw => hm.adversary (by positivity) o v w hw

end QGCT.Gap.Slices.Cut.Tour
