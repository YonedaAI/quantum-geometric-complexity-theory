module

public import QGCT.NameGrowth.Limits
public import QGCT.NameGrowth.Upper

/-!
# The distribution of name lengths

A support is counted once, independently of how many words represent it.
The statistic counts names strictly longer than the specified cutoff.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Real Finset
open scoped Topology Classical

namespace QGCT.NameGrowth

def longNames (k : ℕ) (S : Finset ℕ) : ℕ :=
  (S.filter fun v => k < v.size).card

def cutLength (x : ℝ) (L : ℕ) : ℕ := ⌊x * √(L:ℝ)⌋₊

def profile (c : ℕ) (x : ℝ) : ℝ :=
  scale c * exp (-(8 * scale c) * x)

def deviation (x : ℝ) (L : ℕ) (S : Finset ℕ) : ℝ :=
  (longNames (cutLength x L) S : ℝ) / √(L:ℝ)

def far (c : ℕ) (x δ : ℝ) (L : ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.filter fun S => δ ≤ |deviation x L S - profile c x|

def Typical (c : ℕ) (F : ℕ → Finset (Finset ℕ)) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℕ in atTop,
    ((far c x δ L (F L)).card : ℝ) ≤ (F L).card * exp (-η * √(L:ℝ))

end QGCT.NameGrowth
