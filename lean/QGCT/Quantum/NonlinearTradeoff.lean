module

public import QGCT.Quantum.NonlinearErasure

/-!
# Superlinear total sensitivity after removing all affine gates, immediate copies and arbitrary exceptional gates
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo
open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

variable {m r k A d : ℕ} {C : Circuit signature (m*m) 1} {H : Finset (Fin C.size)}

open scoped Classical
open Filter

theorem distant_charge (D : Distant C r)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (hg : C.size ≤ A*(m*m))
    (hr : radius k A ≤ r) (hh : bits k A*(5*H.card) ≤ m*m) :
    k*(m*m*volume (Labels m)) ≤ charge D.test C H :=
  erased hc D.clean D.far D.count hg hr hh

/-- Under any fixed linear size bound, every fixed linear multiple of the input
length is eventually exceeded by the total mean sensitivity of genuinely
nonlinear gates on one rejecting family. The estimate is simultaneous for
all permitted sets of erased gates, which may depend on this family. -/
theorem nonlinear_changes (k A : ℕ) :
    ∀ᶠ m in atTop, ∀ C : Circuit signature (m*m) 1,
    C.Computes interpretation (single (directedHamiltonian m)) → C.size ≤ A*(m*m) →
    ∃ D : Distant C (depth m), ∀ H : Finset (Fin C.size), bits k A*(5*H.card) ≤ m*m →
      k*(m*m*volume (Labels m)) ≤ ∑ g ∈ genuine D.test C \ H, weight (D.test.signal C g) := by
  filter_upwards [depth_ge (radius k A),eventually_ge_atTop 176] with m ht hm C hc hg
  exact ⟨chosen C hm,fun _ hh => distant_charge _ hc hg ht hh⟩

/-- In particular a positive fraction of all inputs' worth of genuinely
nonlinear gates must each have mean sensitivity above the prescribed d. -/
theorem nonlinear_density (d A : ℕ) :
    ∀ᶠ m in atTop, ∀ C : Circuit signature (m*m) 1,
    C.Computes interpretation (single (directedHamiltonian m)) → C.size ≤ A*(m*m) →
    ∃ D : Distant C (depth m), m*m < bits (A*d+1) A*(5*(high D.test C d).card) := by
  filter_upwards [nonlinear_changes (A*d+1) A,eventually_ge_atTop 1] with m hi hm C hc hg
  obtain ⟨D,hD⟩ := hi C hc hg
  exact ⟨D,lt_of_not_ge fun e =>
    (high_lt D.test C d hg (Nat.mul_pos hm hm)).not_ge (hD _ e)⟩

theorem tradeoff (k : ℕ) :
    ∀ᶠ m in atTop, ∀ C : Circuit signature (m*m) 1,
    C.Computes interpretation (single (directedHamiltonian m)) →
    k*(m*m) < C.size ∨ ∃ D : Distant C (depth m),
      k*(m*m*volume (Labels m)) ≤ ∑ g ∈ genuine D.test C, weight (D.test.signal C g) := by
  filter_upwards [nonlinear_changes k k] with m hi C hc
  rcases lt_or_ge (k*(m*m)) C.size with h|h
  · exact Or.inl h
  obtain ⟨D,hD⟩ := hi C hc h
  exact Or.inr ⟨D,by simpa using hD ∅ (by simp)⟩


end QGCT.Quantum.Nonlinear
