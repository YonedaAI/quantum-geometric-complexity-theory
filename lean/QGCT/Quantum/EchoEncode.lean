module

public import QGCT.Quantum.EchoResidual

/-!
# Adding all exceptional gates to one dictionary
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

/-- Recording all the hard gates charges exactly one extra bit per gate,
regardless of reuse. -/
def enlarged (θ : (J → Bool) → Advice) (d : ℕ) (x : J → Bool) :
    Advice × (↥(T.hard C θ d) → Bool) :=
  (θ x,fun g => T.signal C g x)

lemma enlarged_card [Fintype Advice] (θ : (J → Bool) → Advice) (d : ℕ)
    (he : Fintype.card Advice ≤ 2^h) :
    Fintype.card (Advice × (↥(T.hard C θ d) → Bool)) ≤ 2^(h+(T.hard C θ d).card) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,pow_add]
  exact Nat.mul_le_mul_right _ he

lemma recode (θ : (J → Bool) → Advice) (d : ℕ) (g : Fin C.size) :
    ∃ F : (J → Bool) → Set (J → Bool), weight F ≤ d*Fintype.card (J → Bool) ∧
      ∀ x y, T.enlarged C θ d x = T.enlarged C θ d y → F x = F y →
        T.signal C g x = T.signal C g y := by
  by_cases hg : g ∈ T.hard C θ d
  · refine ⟨fun _ => ∅,by simp [weight,influence,paid],?_⟩
    exact fun x y e _ => congrFun (congrArg Prod.snd e) ⟨g,hg⟩
  obtain ⟨F,hF,h⟩ := not_not.mp (mt (T.hard_iff C).mpr hg)
  exact ⟨F,hF,fun x y e => h x y (congrArg Prod.fst e)⟩

theorem encode (θ : (J → Bool) → Advice) (d : ℕ) (hc : Clean T) :
    ∃ R : Wire n C.size → (J → Bool) → Set (J → Bool),
      (∀ i, weight (R (.input i)) ≤ Fintype.card (J → Bool)) ∧
      (∀ g, weight (R (.gate g)) ≤ d * Fintype.card (J → Bool)) ∧
      Describes (T.records C) (T.enlarged C θ d) (fun x v => R (source C v) x) := by
  choose F hF hf using T.recode C θ d
  let R := Wire.elim (fun i : Fin n => part (fun x => T.row x i)) F
  refine ⟨R,fun i => (part_weight (fun x => T.row x i)).trans_le (hc.raw_load i),hF,?_⟩
  intro x y e v
  change R (source C v) x = R (source C v) y → _
  unfold records value
  cases source C v with
  | input i =>
    intro h
    have := (part_iff (fun z => T.row z i) x y).mp h
    simpa using this
  | gate g => exact hf g x y e

end Test

end QGCT.Quantum.Echo
