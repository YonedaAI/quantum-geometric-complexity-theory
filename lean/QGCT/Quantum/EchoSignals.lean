module

public import QGCT.Quantum.EchoWires

/-!
# Charging the actual gates only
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

def wires (x : J → Bool) := C.program.trace interpretation (T.row x)

def signals (x : J → Bool) (g : Fin C.size) := T.signal C g x

def extend (z : (J → Bool) → Fin C.size → Symbol) (x : J → Bool) :
    Wire n C.size → Bool ⊕ Symbol :=
  Wire.elim (fun i => .inl (T.row x i)) fun g => .inr (z x g)

omit [Fintype J] in
lemma extend_decodes (hd : Describes (T.signals C) θ z) :
    Describes (T.wires C) θ (T.extend C z) := by
  intro x y he v hv
  cases v with
  | input i => simpa [extend,wires] using hv
  | gate g => exact hd _ _ he _ (Sum.inr.inj hv)

lemma extend_bound (z : (J → Bool) → Fin C.size → Symbol) (hp : Clean T) :
    ∑ w, influence (T.extend C z) w ≤ n*volume J + ∑ g, influence z g := by
  have hi (i : Fin n) : influence (T.extend C z) (.input i) ≤ volume J := by
    apply le_trans _ (hp.raw_load i)
    unfold influence
    refine sum_le_sum fun x _ => sum_le_sum fun j _ => ?_
    by_cases h : T.row (flip x j) i = T.row x i <;> simp [paid,extend,h]
  have hg (g : Fin C.size) : influence (T.extend C z) (.gate g) = influence z g := by
    simp [influence,paid,extend]
  have hs := sum_le_sum (s:=univ) fun i _ => hi i
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  rw [← Equiv.sum_comp (Wire.equiv n C.size).symm,Fintype.sum_sum_type]
  exact Nat.add_le_add hs (le_of_eq (sum_congr rfl fun g _ => hg g))

end Test

end QGCT.Quantum.Echo
