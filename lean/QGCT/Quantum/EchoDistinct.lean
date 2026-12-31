module

public import QGCT.Quantum.EchoSignals

/-!
# Superlinear total residual sensitivity with no reuse multiplier
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

variable {n m : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g q : Fin C.size} {w : Wire n C.size} {x y z : BitString n}

open scoped Classical

variable {J : Type} [Fintype J] {f : BooleanFunction n}
    {r h : ℕ} {x' y' : J → Bool} {S : Finset J}

variable {Advice Symbol : Type} {θ : (J → Bool) → Advice} {d : ℕ}
    {T : Test f J}

namespace Test

variable (T : Test f J) (C : Circuit signature n 1)

variable {z : (J → Bool) → Fin C.size → Symbol}

private lemma gate_aux {k n U E B : ℕ}
    (h₁ : 150*(k+1)*(n*U) ≤ 150*B) (h₂ : B ≤ n*U + E) : k*(n*U) ≤ E := by
  linarith only [h₁,h₂]

/-- With a fixed linear bound on circuit size, the total mean sensitivity
can exceed any prescribed linear factor, even after an arbitrary shared
dictionary below the corresponding threshold. Each gate is counted once. -/
theorem gate_load [Fintype Advice] [Fintype Symbol] {k A : ℕ}
    (hc : C.Computes interpretation (single f)) (hp : Clean T)
    (ha : T.Far C S r) (hs : n ≤ 44*S.card) (hg : C.size ≤ A*n)
    (hr : reach (150*(k+1)) (1+3*A) ≤ r)
    (hd : Describes (T.signals C) θ z) (he : Fintype.card Advice ≤ 2^h)
    (hh : tax (150*(k+1)) (1+3*A)*h ≤ n) :
    k*(n*volume J) ≤ ∑ g, influence z g := by
  have hv : Fintype.card (Site C) ≤ (1+3*A)*n := by
    rw [add_mul,one_mul,mul_assoc]
    exact (site_bound C).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hg) _)
  have hu := Crosses.amplify (G:=venue C) (ν:=source C) (data:=T.wires C)
    (T.crossing C hc) (clustered C) ha ((raw_inj C).comp T.inj)
    hs (by omega) hv (by omega) hr (T.extend_decodes C hd) he hh
  exact gate_aux hu (T.extend_bound C z hp)

end Test

end QGCT.Quantum.Echo
