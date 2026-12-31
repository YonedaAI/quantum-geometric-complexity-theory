module

public import QGCT.Quantum.LocalizeTests

/-!
# Exact preservation of the unrestricted output
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Localize

variable {n s : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g : Fin C.size} {w : Wire n C.size}
  {x : BitString n}

namespace Assignment

variable (M : Assignment A)

lemma value_main (x : BitString n) (g : Fin C.size) :
    M.value x (lift (.gate g)) = read (M.synth g) (M.value x) :=
  M.value_block x g 11

lemma activated_main (h : M.pulse x g = true) :
    M.value x (lift (.gate g)) = traceAt C M.z (.gate g) := by
  have hz : M.pulse M.z g = true := by
    by_contra! hh
    rw [M.inactive (Bool.eq_false_iff.mpr hh) x] at h
    contradiction
  let t := traceAt C M.z ∘ (C.program.lines g).wires
  have he : M.target g = desired (C.program.lines g).op (interpretation (C.program.lines g).op t) := by
    rw [target,trace_gate];rfl
  rw [value_main,synth,ite_eq_left hz,trace_gate]
  refine Eq.trans ?_ (desired_ok _ t)
  apply congrArg (interpretation (C.program.lines g).op)
  funext a
  change M.value x (ref g (index (place (C:=C) g a))) = _
  rw [mask_value _ _ _ _ hz,ite_eq_left h,he]

theorem value_lift (x : BitString n) (w : Wire n C.size) :
    M.value x (lift w) = M.signal x w := by
  induction w using C.program.wire_induction with
  | input i => rw [signal,watch_input];rfl
  | gate g ih =>
    cases ht : M.pulse x g with
    | true => exact (M.activated_main ht).trans (M.pulse_on ht).symm
    | false =>
      obtain ⟨hg,ha⟩ := M.pulse_off ht
      have he (a) : M.value x (lift ((C.program.lines g).wires a)) =
          traceAt C x ((C.program.lines g).wires a) := by
        rw [ih a,signal,ha _ (mem_image_of_mem _ (mem_univ a))]
        rfl
      rw [signal,hg,value_main,synth]
      simp only [Bool.false_eq_true,↓reduceIte]
      rw [trace_gate]
      split
      · rename_i hz
        apply congrArg (interpretation (C.program.lines g).op)
        funext a
        change M.value x (ref g (index (place (C:=C) g a))) = _
        rw [mask_value _ _ _ _ hz,ht]
        simpa only [M.child_wire,Function.comp_apply,Bool.false_eq_true,↓reduceIte] using he a
      exact congrArg (interpretation (C.program.lines g).op) (funext he)

theorem computes {f : BooleanFunction n} (hc : C.Computes interpretation (single f)) :
    M.circuit.Computes interpretation (single f) := by
  intro x
  funext i
  rw [Subsingleton.elim i 0]
  change M.value x (lift (C.outputs 0)) = _
  rw [value_lift,signal,watch_output]
  exact congrFun (hc x) 0

end Assignment

end QGCT.Quantum.Localize
