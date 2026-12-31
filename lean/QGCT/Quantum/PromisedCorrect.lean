module

public import QGCT.Quantum.PromisedTrace

/-!
# Preservation on the promise
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Promised

variable {n s : ℕ} {C : Circuit signature n 1} {H : Finset (Fin C.size)}
  {z x : BitString n} {T : Finset (Fin n)} {g : Fin C.size}
  {P : BitString n → Prop}

namespace Plan

variable (D : Plan C H z T)

lemma active (hx : Scope.Fixed x z (D.pins g)) (hg : g ∉ H) :
    D.value x (ref g 17) = targetValue (D.value x ∘ transfer) (D.target g) := by
  rw [D.last_value _ hg,D.retained,D.substitute,D.complement,(D.on_iff _ _).mpr hx]
  simp

theorem correct (hD : D.Valid P) (hx : P x) (w : Wire n C.size) :
    D.value x (transfer w) = traceAt C x w := by
  induction w using WellFounded.induction (measure Wire.rank).wf with
  | h w ih =>
    cases w with
    | input _ => rfl
    | gate g =>
      have hr (a) : D.value x (transfer ((C.program.lines g).wires a)) =
          traceAt C x ((C.program.lines g).wires a) :=
        ih _ (Nat.lt_succ_of_le (Surplus.legal C g a))
      rw [transfer]
      by_cases hg : g ∈ H
      · rw [value_block,trace_gate]
        change read (last H g) _ = _
        rw [last,ite_eq_left hg]
        exact congrArg (interpretation (C.program.lines g).op) (funext hr)
      by_cases he : Scope.Fixed x z (D.pins g)
      · rw [D.active he hg,hD g hg x hx he]
        cases ht : D.target g with
        | inl _ => rfl
        | inr w => exact ih _ (Nat.lt_succ_of_le (D.legal g w ht))
      have hn : D.value x (ref g 10) = false := Bool.eq_false_iff.mpr
        (fun h => he ((D.on_iff _ _).mp h))
      rw [D.last_value _ hg,D.retained,D.substitute,D.actual,D.complement,hn,trace_gate]
      simp only [Bool.not_false,Bool.true_and,Bool.false_and,Bool.or_false]
      exact congrArg (interpretation (C.program.lines g).op) (funext hr)

def result := fun x => D.circuit.eval interpretation x 0

theorem computes : D.circuit.Computes interpretation (single D.result) := by
  intro x
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem agrees (hD : D.Valid P) {f : BooleanFunction n}
    (hc : C.Computes interpretation (single f)) (x : BitString n) (hx : P x) :
    D.result x = f x :=
  (D.correct hD hx _).trans (congrFun (hc x) 0)

end Plan

end QGCT.Quantum.Promised
