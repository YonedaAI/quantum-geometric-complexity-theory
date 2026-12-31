module

public import QGCT.Quantum.NonlinearJoint

/-!
# Exponential joint range on the genuinely nonlinear, high-sensitivity gates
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

def allowance (k A n : ℕ) := n/(5*bits k A)

theorem distant_joint (D : Distant C r)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (hg : C.size ≤ A*(m*m))
    (hr : radius k A ≤ r) (hd : diversity D.test C H ≤ 2^(allowance k A (m*m))) :
    k*(m*m*volume (Labels m)) ≤ charge D.test C H :=
  joint hc D.clean D.far D.count hg hr hd (budget _ _ _)

/-- The erased set need not be small. Its **joint range** on the selector
is the only property used, even if all erased gates are distinct. -/
theorem joint_changes (k A : ℕ) :
    ∀ᶠ m in atTop, ∀ C : Circuit signature (m*m) 1,
    C.Computes interpretation (single (directedHamiltonian m)) → C.size ≤ A*(m*m) →
    ∃ D : Distant C (depth m), ∀ H : Finset (Fin C.size),
      diversity D.test C H ≤ 2^(allowance k A (m*m)) →
      k*(m*m*volume (Labels m)) ≤ ∑ g ∈ genuine D.test C \ H, weight (D.test.signal C g) := by
  filter_upwards [depth_ge (radius k A),eventually_ge_atTop 176] with m ht hm C hc hg
  exact ⟨chosen C hm,fun _ hd => distant_joint _ hc hg ht hd⟩

/-- For every fixed d, the genuinely nonlinear gates of mean sensitivity
strictly above d realize exponentially many joint Boolean assignments on one
rejecting family whenever the circuit has only linearly many gates. -/
theorem high_diversity (d A : ℕ) :
    ∀ᶠ m in atTop, ∀ C : Circuit signature (m*m) 1,
    C.Computes interpretation (single (directedHamiltonian m)) → C.size ≤ A*(m*m) →
    ∃ D : Distant C (depth m), 2^(allowance (A*d+1) A (m*m)) <
        diversity D.test C (high D.test C d) := by
  filter_upwards [joint_changes (A*d+1) A,eventually_ge_atTop 1] with m hi hm C hc hg
  obtain ⟨D,hD⟩ := hi C hc hg
  exact ⟨D,lt_of_not_ge fun e =>
    (high_lt D.test C d hg (Nat.mul_pos hm hm)).not_ge (hD _ e)⟩


end QGCT.Quantum.Nonlinear
