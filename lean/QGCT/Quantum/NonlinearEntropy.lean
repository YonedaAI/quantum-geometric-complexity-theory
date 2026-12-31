module

public import QGCT.Quantum.NonlinearDiversity

/-!
# Linear joint Shannon entropy on genuinely nonlinear gates above any fixed sensitivity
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

theorem distant_entropy (D : Distant C r)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (hg : C.size ≤ A*(m*m))
    (hr : radius k A ≤ r)
    (he : EntropyAtMost (vector D.test C H) (allowance k A (m*m))) :
    k*(m*m*volume (Labels m)) ≤ charge D.test C H := by
  have hd (g) (e : g ∈ H) : Reads (vector D.test C H) (D.test.signal C g) :=
    fun _ _ eq => congrFun eq ⟨g,e⟩
  exact compressed hc D.clean D.far D.count hg hr hd he.price (budget _ _ _)

/-- Delete any gates whose joint Boolean trace has entropy at most the
allowance, even if their range is large. Only the genuinely nonlinear gates
outside the erased collection contribute to the lower bound. -/
theorem entropy_changes (k A : ℕ) :
    ∀ᶠ m in atTop, ∀ C : Circuit signature (m*m) 1,
    C.Computes interpretation (single (directedHamiltonian m)) → C.size ≤ A*(m*m) →
    ∃ D : Distant C (depth m), ∀ H : Finset (Fin C.size),
      EntropyAtMost (vector D.test C H) (allowance k A (m*m)) →
      k*(m*m*volume (Labels m)) ≤ ∑ g ∈ genuine D.test C \ H, weight (D.test.signal C g) := by
  filter_upwards [depth_ge (radius k A),eventually_ge_atTop 176] with m ht hm C hc hg
  exact ⟨chosen C hm,fun _ he => distant_entropy _ hc hg ht he⟩

/-- Let d and the linear gate budget A be fixed. For large m, the actual
joint Shannon entropy in bits of all the genuinely nonlinear gates of mean
sensitivity above d is **strictly larger** than floor(N/(5 bits(Ad+1,A))).
Here N=m². The law on selectors is uniform. -/
theorem high_entropy (d A : ℕ) :
    ∀ᶠ m in atTop, ∀ C : Circuit signature (m*m) 1,
    C.Computes interpretation (single (directedHamiltonian m)) → C.size ≤ A*(m*m) →
    ∃ D : Distant C (depth m),
      ¬EntropyAtMost (vector D.test C (high D.test C d)) (allowance (A*d+1) A (m*m)) := by
  filter_upwards [entropy_changes (A*d+1) A,eventually_ge_atTop 1] with m hi hm C hc hg
  obtain ⟨D,hD⟩ := hi C hc hg
  exact ⟨D,fun e => (high_lt D.test C d hg (Nat.mul_pos hm hm)).not_ge (hD _ e)⟩


end QGCT.Quantum.Nonlinear
