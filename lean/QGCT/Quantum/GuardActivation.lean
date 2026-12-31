module

public import QGCT.Quantum.GuardCharge
public import QGCT.Quantum.ScopeFront

/-!
# Following an actual change through the local explanations

If every earlier changed surviving wire has its guard satisfied,
a changed original gate must have received its local assignment.
An earlier gate outside the live set then reduces to a single
changed signed wire. This is why a gate can be bypassed many rounds
before its equation is used.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    (D : Chart C A)

variable {x y : BitString n} {g : Fin C.size}

abbrev sig (C : Circuit signature n 1) (g : Fin C.size) (x : BitString n) :=
  traceAt C x (.gate g)

structure Shielded (x y : BitString n) (g : Fin C.size) : Prop where
  raw : ∀ i, x i ≠ y i → Fixed x D.z (D.shield (.input i))
  gate : ∀ h ∈ D.live, h < g → sig C h x ≠ sig C h y → Fixed x D.z (D.shield (.gate h))

lemma fixed_other (hv : Varies x y D.active) (h : Fixed x D.z (D.context g)) :
    Fixed y D.z (D.context g) := by
  intro i hi
  exact (hv i (disjoint_left.mp (D.free g) hi)).symm.trans (h _ hi)

lemma activate (hv : Varies x y D.active) (g : Fin C.size)
    (hs : D.Shielded x y g) (he : sig C g x ≠ sig C g y) :
    Fixed x D.z (D.context g) := by
  obtain ⟨a,h⟩ := Scope.Masking.Anchors.changed_slot he
  let p : C.Slot := ⟨g,a⟩
  change traceAt C x (C.slotWire p) ≠ traceAt C y (C.slotWire p) at h
  suffices hz : Fixed x D.z (D.shield (D.source (C.slotWire p))) from
    fun i hi => hz i (D.shield_sub p hi)
  cases hw : C.slotWire p with
  | input i =>
    rw [hw] at h
    exact hs.raw i h
  | gate u =>
    rw [hw] at h
    have hu : u < g := C.program.lt_of_lines_wires_eq_gate _ _ _ hw
    by_cases hl : u ∈ D.live
    · rw [source,ite_eq_left hl]
      exact hs.gate u hl hu h
    have hs' : D.Shielded x y u :=
      ⟨hs.raw,fun v hv' ht => hs.gate v hv' (ht.trans hu)⟩
    have hx := activate hv u hs' h
    obtain ⟨w,hd,hw'⟩ := D.changed hx (D.fixed_other hv hx) h
    have ha : D.source (.gate u) = w := by
      rw [source,ite_eq_right hl]
      cases hf : D.form u with
      | pass a =>
        rw [hf] at hd
        cases a with
        | fixed => simp [Form.deps,Atom.deps] at hd
        | lit v b => exact (mem_singleton.mp hd).symm
      | pair => exact (hl (D.hard _ (by rw [hf];rfl))).elim
    rw [ha]
    cases w with
    | input i => exact hs.raw i hw'
    | gate v =>
      have hh := D.prior _ _ hd
      exact hs.gate v hh.1 (hh.2.trans hu) hw'
termination_by g.val
decreasing_by exact hu

lemma honest (hv : Varies x y D.active) (hs : D.Shielded x y g)
    (he : sig C g x ≠ sig C g y) :
    ∃ w ∈ (D.form g).deps, traceAt C x w ≠ traceAt C y w := by
  have hx := D.activate hv _ hs he
  exact D.changed hx (D.fixed_other hv hx) he

lemma control {i : Fin n} (hb : g ∈ D.binary) (hi : Wire.input i ∈ (D.form g).deps) :
    ∃ b, ∀ x y : BitString n, Fixed x D.z (D.context g) → Fixed y D.z (D.context g) →
      x i = b → y i = b → sig C g x = sig C g y := by
  obtain ⟨b,c,h⟩ := Form.force (D.mem_binary.mp hb) hi
  have force (u : BitString n) (hu : Fixed u D.z (D.context g)) (he : u i = b) :
      sig C g u = c := by
    let f := fun p => Atom.fixed (W:=Wire n C.size) (traceAt C u p)
    have hf : f (.input i) = .fixed b := congrArg Atom.fixed he
    have hval := (D.form g).eval_subst f (traceAt C u)
    rw [h f hf] at hval
    exact (D.explain _ _ hu).symm.trans hval.symm
  exact ⟨b,fun x y hx hy h₁ h₂ => (force x hx h₁).trans (force y hy h₂).symm⟩

lemma out_change {f : BooleanFunction n} (hc : C.Computes interpretation (single f))
    (h : f x ≠ f y) : sig C D.out x ≠ sig C D.out y := by
  unfold sig
  rw [← D.output]
  change C.eval interpretation x 0 ≠ C.eval interpretation y 0
  rw [hc,hc,single_apply,single_apply]
  exact h

end QGCT.Quantum.Guard.Chart
