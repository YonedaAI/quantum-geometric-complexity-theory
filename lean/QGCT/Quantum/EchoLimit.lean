module

public import QGCT.Quantum.EchoLog

/-!
# A superlinear size criterion robust to highly reused exceptional gates
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Token

variable {m r t h : ℕ} {C : Circuit signature (m*m) 1}

open scoped Classical


open Filter

/-- Sublinear shared information plus a sublinear count of exceptions
suffices for a superlinear size lower bound. All thresholds refer to
the same family of rejecting inputs chosen for that circuit. -/
theorem above_linear (d k : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ m in atTop, ∀ C : Circuit signature (m*m) 1,
    C.Computes interpretation (single (directedHamiltonian m)) →
    ∃ D : Distant C (depth m),
    ∀ {Advice : Type} [Fintype Advice] {h : ℕ} (θ : (Labels m → Bool) → Advice),
    Fintype.card Advice ≤ 2^h → factor k d*(h+(D.test.hard C θ d).card) < m*m →
    k*(m*m) < C.size := by
  filter_upwards [depth_ge (radius k d),eventually_ge_atTop 176] with m ht hm C hc
  refine ⟨chosen C hm,?_⟩
  intro Advice _ h θ he hsmall
  exact lt_of_not_ge fun hg => (not_le_of_gt hsmall) ((chosen C hm).density hc ht hd hg he θ)

/-- For a linear-size family, the number of distinct gates above each
fixed mean-sensitivity threshold has positive lower density. This holds
even for the least possible residual sensitivity after arbitrary advice. -/
theorem many_expensive (d k : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ m in atTop, ∀ C : Circuit signature (m*m) 1,
    C.Computes interpretation (single (directedHamiltonian m)) → C.size ≤ k*(m*m) →
    ∃ D : Distant C (depth m),
    ∀ {Advice : Type} [Fintype Advice] {h : ℕ} (θ : (Labels m → Bool) → Advice),
    Fintype.card Advice ≤ 2^h → 2*factor k d*h ≤ m*m →
    m*m ≤ 2*factor k d*(D.test.hard C θ d).card := by
  filter_upwards [depth_ge (radius k d),eventually_ge_atTop 176] with m ht hm C hc hg
  exact ⟨chosen C hm,fun θ he ha => (chosen C hm).tail hc ht hd hg he ha θ⟩

end QGCT.Quantum.Echo
