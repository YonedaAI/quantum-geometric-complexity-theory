module

public import QGCT.Quantum.SurplusLines
public import QGCT.Quantum.SignalBudget

/-!
# Consequences of minimization for a gate and its successors

At any gate of positive arity, forcing either value must change
the output on some input. On this input, any region containing the
gate but missing the output has a changed wire feeding a changed
gate outside the region.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n : ℕ} {C : Circuit signature n 1} {g : Fin C.size}
    {x : BitString n} {v : Wire n C.size → Bool}

lemma Normal.change (hn : Normal C) (g : Fin C.size) (R : Line signature n C.size)
    (hr : ∀ a, (R.wires a).rank ≤ g.val) (hp : price R < price (C.program.lines g)) :
    ∃ (x : BitString n) (v : Wire n C.size → Bool),
      (∀ i, v (.input i) = x i) ∧
      (∀ j, j ≠ g → v (.gate j) = read (C.program.lines j) v) ∧
      v (.gate g) = read R v ∧ v (C.outputs 0) ≠ traceAt C x (C.outputs 0) := by
  by_contra! h
  let L := Function.update C.program.lines g R
  have hl : Legal L := by
    intro j
    by_cases hj : j = g
    · subst j; rw [show L g = R from Function.update_self ..];exact hr
    rw [show L j = C.program.lines j from Function.update_of_ne hj ..]
    exact legal C j
  have hle := hn.rewrite L hl (fun x v hi he => h x v hi
    (fun j hj => by simpa only [L,Function.update_of_ne hj] using he j)
    (by simpa only [L,Function.update_self] using he g))
  apply (not_lt_of_ge hle)
  apply sum_lt_sum
  · intro j _
    by_cases hj : j = g
    · subst j; simpa only [L,Function.update_self] using hp.le
    simp [L,hj]
  exact ⟨g,mem_univ _,by simpa only [L,Function.update_self] using hp⟩

lemma Normal.no_cheaper (hn : Normal C) (g : Fin C.size) (R : Line signature n C.size)
    (hr : ∀ a, (R.wires a).rank ≤ g.val)
    (he : ∀ x, traceAt C x (.gate g) = read R (traceAt C x)) :
    price (C.program.lines g) ≤ price R := by
  by_contra! hp
  obtain ⟨x,v,hi,hj,hg,ho⟩ := hn.change g R hr hp
  have H (w : Wire n C.size) : v w = traceAt C x w := by
    induction w using WellFounded.induction (measure Wire.rank).wf with
    | h w ih =>
      cases w with
      | input i => exact hi i
      | gate j =>
        by_cases e : j = g
        · subst j
          rw [he,hg]
          unfold read
          exact congrArg _ (funext fun a => ih (R.wires a) (Nat.lt_succ_of_le (hr a)))
        rw [hj _ e,trace_gate]
        unfold read
        exact congrArg _ (funext fun a => ih ((C.program.lines j).wires a)
          (Nat.lt_succ_of_le (legal C j a)))
  exact ho (H _)

structure Shift (C : Circuit signature n 1) (g : Fin C.size) (x : BitString n)
    (v : Wire n C.size → Bool) : Prop where
  inputs : ∀ i, v (.input i) = x i
  gates : ∀ j, j ≠ g → v (.gate j) = read (C.program.lines j) v
  output : v (C.outputs 0) ≠ traceAt C x (C.outputs 0)

lemma Normal.shift (hn : Normal C) (g : Fin C.size)
    (hg : 0 < signature.Arity (C.program.lines g).op) (b : Bool) :
    ∃ x v, Shift C g x v ∧ v (.gate g) = b := by
  let R : Line signature n C.size := ⟨Op.const b,fun i => i.elim0⟩
  have hp : price R = 0 := by simp [R,price,signature]
  obtain ⟨x,v,hi,hj,he,ho⟩ := hn.change g R (fun i => i.elim0)
    (by rw [hp]; exact hg.trans_le (Nat.le_add_right _ _))
  exact ⟨x,v,⟨hi,hj,ho⟩,he⟩

namespace Shift

variable (h : Shift C g x v)
include h

lemma source : v (.gate g) ≠ traceAt C x (.gate g) := by
  intro e
  apply h.output
  apply C.program.wire_induction (P:=fun w => v w = traceAt C x w) (fun i => h.inputs i)
  intro j ih
  by_cases hj : j = g
  · subst j; exact e
  rw [h.gates _ hj,trace_gate]
  unfold read
  exact congrArg _ (funext ih)

lemma leak (U : Finset (Fin C.size)) (hg : g ∈ U)
    (ho : ∀ j ∈ U, C.outputs 0 ≠ .gate j) :
    ∃ j ∈ U, ∃ k ∉ U, Wire.gate j ∈ args C k ∧
      v (.gate j) ≠ traceAt C x (.gate j) ∧ v (.gate k) ≠ traceAt C x (.gate k) := by
  by_contra! hc
  apply h.output
  refine C.program.wire_induction (P:=fun w =>
    (∀ j ∈ U, w ≠ .gate j) → v w = traceAt C x w)
    (fun i _ => h.inputs i) ?_ _ ho
  intro k ih hk
  have hk' : k ∉ U := fun h => hk k h rfl
  by_contra hne
  apply hne
  rw [h.gates k (fun e => hk' (e.symm ▸ hg)),trace_gate]
  unfold read
  apply congrArg
  funext a
  by_cases ha : ∃ j ∈ U, (C.program.lines k).wires a = .gate j
  · obtain ⟨j,hj,he⟩ := ha
    have he' : Wire.gate j ∈ args C k := mem_image.mpr ⟨_,mem_univ a,he⟩
    simp only [Function.comp_apply,he]
    exact Classical.byContradiction fun h => hne (hc j hj k hk' he' h)
  exact ih a (by simpa using ha)

end Shift

lemma Normal.successor (hn : Normal C) (g : Fin C.size)
    (hg : 0 < signature.Arity (C.program.lines g).op) (ho : C.outputs 0 ≠ .gate g) :
    ∃ j, Wire.gate g ∈ args C j := by
  obtain ⟨x,v,h,_⟩ := hn.shift g hg false
  obtain ⟨k,hk,j,_,hj,_⟩ := h.leak {g} (by simp) (by simpa)
  exact ⟨j,(mem_singleton.mp hk) ▸ hj⟩

end QGCT.Quantum.Surplus
