module

public import QGCT.Quantum.PulseTables

/-!
# The sensitivity tradeoff on every directed palette
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Pulse

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {n r s t h : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g : Fin C.size} {w : Wire n C.size} {x y : BitString n}
    {A B : Finset (Fin n)}

open scoped Classical

variable {J : Type} [Fintype J] {f : BooleanFunction n} {T : Test f J}
    {S : Finset J} {a b : J → Bool}

variable {Advice Symbol : Type} [Fintype Advice] [Fintype Symbol]
    {θ : (J → Bool) → Advice} {z : (J → Bool) → Fin C.size → Symbol}

variable {p : ℕ}

omit [Fintype J] in
lemma Ready.mono (a : Ready C T r p) (ht : t ≤ r) : Ready C T t p := by
  obtain ⟨hp,S,hS,c,hc⟩ := a
  exact ⟨hp,S,hS,c,fun j g h₁ h₂ => hc j g (h₁.mono ht) (h₂.mono ht)⟩

theorem Ready.load (a : Ready C T r p) (hc : C.Computes interpretation (single f))
    (hd : Describes (T.signals C) θ z) (he : Fintype.card Advice ≤ 2^h) :
    r*(n*volume J) ≤ 44*(p*(r*(h*volume J)) + ∑ g, influence z g) := by
  obtain ⟨hp,S,hS,hs⟩ := a
  have hl := hs.load hc hp hd he
  linarith only [hl,Nat.mul_le_mul_left (r*volume J) hS]

theorem Ready.stable (a : Ready C T r p) (hc : C.Computes interpretation (single f))
    (hd : Describes (T.signals C) θ z) (he : Fintype.card Advice ≤ 2^h)
    (hh : 88*p*h ≤ n) :
    r*(n*volume J) ≤ 88*∑ g, influence z g := by
  have hl := a.load hc hd he
  linarith only [hl,Nat.mul_le_mul_left (r*volume J) hh]

theorem Ready.actual (a : Ready C T r p) (hc : C.Computes interpretation (single f)) :
    r*(n*volume J) ≤ 44*∑ g, influence (T.signals C) g := by
  have hd : Describes (T.signals C) (fun _ => ()) (T.signals C) := fun _ _ _ _ e => e
  simpa only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add] using
    a.load hc hd (h:=0) (by simp)

end QGCT.Quantum.Pulse
