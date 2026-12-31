module

public import QGCT.Quantum.EchoDistinct

/-!
# A scale-changing disjunction on unrestricted shared Hamiltonian DAGs
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Token

variable {m r t h : ℕ} {C : Circuit signature (m*m) 1}

open scoped Classical


namespace Distant

variable (D : Distant C r) {Advice Symbol : Type}
    {θ : (Labels m → Bool) → Advice} {d k : ℕ}

theorem distinct [Fintype Advice] [Fintype Symbol] {A : ℕ}
    {z : (Labels m → Bool) → Fin C.size → Symbol}
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (hg : C.size ≤ A*(m*m))
    (hr : reach (150*(k+1)) (1+3*A) ≤ r)
    (hd : Describes (D.test.signals C) θ z) (he : Fintype.card Advice ≤ 2^h)
    (hh : tax (150*(k+1)) (1+3*A)*h ≤ m*m) :
    k*(m*m*volume (Labels m)) ≤ ∑ g, influence z g :=
  D.test.gate_load C hc D.clean D.far D.count hg hr hd he hh

end Distant

open Filter

/-- Under a fixed linear size cap, the total changes of the local symbols
on the selected rejecting family are superlinear in input length, even if
any sublinear number of arbitrary shared bits is supplied. The quantity
on the right sums over gates once, independently of the number of reads. -/
theorem gate_changes (k A : ℕ) :
    ∀ᶠ m in atTop, ∀ C : Circuit signature (m*m) 1,
    C.Computes interpretation (single (directedHamiltonian m)) → C.size ≤ A*(m*m) →
    ∃ D : Distant C (depth m),
    ∀ {Advice Symbol : Type} [Fintype Advice] [Fintype Symbol] {h : ℕ}
      (θ : (Labels m → Bool) → Advice) (z : (Labels m → Bool) → Fin C.size → Symbol),
    Describes (D.test.signals C) θ z → Fintype.card Advice ≤ 2^h →
    tax (150*(k+1)) (1+3*A)*h ≤ m*m →
    k*(m*m*volume (Labels m)) ≤ ∑ g, influence z g := by
  filter_upwards [depth_ge (reach (150*(k+1)) (1+3*A)),eventually_ge_atTop 176]
    with m ht hm C hc hg
  exact ⟨chosen C hm,fun _ _ hd he hh => (chosen C hm).distinct hc hg ht hd he hh⟩

/-- Every circuit computing directed Hamiltonicity has a superlinear
combined cost in gates and mean signal changes on a rejecting family.
This does not separately lower-bound either quantity by a superlinear function. -/
theorem tradeoff (k : ℕ) :
    ∀ᶠ m in atTop, ∀ C : Circuit signature (m*m) 1,
    C.Computes interpretation (single (directedHamiltonian m)) →
    k*(m*m) < C.size ∨ ∃ D : Distant C (depth m),
      k*(m*m*volume (Labels m)) ≤ ∑ g, influence (D.test.signals C) g := by
  filter_upwards [gate_changes k k] with m hm C hc
  rcases lt_or_ge (k*(m*m)) C.size with h|h
  · exact Or.inl h
  obtain ⟨D,hD⟩ := hm C hc h
  exact Or.inr ⟨D,hD (h:=0) (fun _ => ()) _ (fun _ _ _ _ e => e) (by simp) (by simp)⟩

end QGCT.Quantum.Echo
