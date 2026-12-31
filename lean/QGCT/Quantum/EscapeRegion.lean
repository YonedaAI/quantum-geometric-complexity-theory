module

public import QGCT.Quantum.EscapeEnclosure

/-!
# Reserved readers cannot enclose a small cone of an essential input

The reserved gates may include auxiliary readers of omitted labels. Their local two-use property suffices for the boundary argument.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

def boundary (C : Circuit signature (m*m) 1) (P : Finset (Fin C.size)) :=
  P.biUnion (users C) \ P

lemma boundary_iff : g ∈ boundary C P ↔ (∃ r ∈ P, Feeds C r g) ∧ g ∉ P := by
  simp [boundary]

def Low (C : Circuit signature (m*m) 1) (i : Fin (m*m)) :=
  ∃ g h, ∀ r, Reads C i r → r = g ∨ r = h

lemma low (a : Arm A i g) : Low C i := by
  obtain ⟨h,ne,e⟩ := a.another
  exact ⟨g,h,fun _ => a.pair e ne⟩

lemma Low.limit (a : Low C i) (eg : Reads C i g) (eh : Reads C i h) (ne : g ≠ h)
    (er : Reads C i r) : r = g ∨ r = h := by
  obtain ⟨u,v,e⟩ := a
  have := e g eg
  have := e h eh
  have := e r er
  grind

variable (f : Rigid A)

include f

/-- The set J allows a shared reader of i itself to serve as a
boundary control. Its second raw input has at most two readers. -/
theorem intercepted {J : Finset (Fin C.size)} (hi : i ∈ arcInputs m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (he : P.Nonempty) (hr : ∀ g, Reads C i g → g ∈ P ∨ g ∈ J)
    (hp : ∀ g ∈ P, Binary C g ∧ C.outputs 0 ≠ .gate g)
    (hb : boundary C P ⊆ reserved A)
    (hj : ∀ g ∈ J, g ∉ P ∧ Reads C i g ∧ Binary C g ∧ ∃ j, j ≠ i ∧ Reads C j g ∧ Low C j) :
    m ≤ (boundary C P ∪ J).card+2 := by
  obtain ⟨d,hd⟩ := he
  let : Nonempty (Fin C.size) := ⟨d⟩
  let : Nonempty (Fin (m*m)) := ⟨i⟩
  let : Nonempty (Wire (m*m) C.size) := ⟨.input i⟩
  let B := boundary C P ∪ J
  have data (g) (hg : g ∈ B) : ∃ j w, j ≠ i ∧ Low C j ∧ g ∉ P ∧
      (w = Wire.input i ∨ ∃ p ∈ P, w = Wire.gate p) ∧ Pair C g (.input j) w := by
    by_cases e : g ∈ J
    · obtain ⟨hn,eg,ag,j,ne,ej,l⟩ := hj g e
      exact ⟨j,.input i,ne,l,hn,Or.inl rfl,ag.both ej eg (by simp [ne])⟩
    have h := (mem_union.mp hg).resolve_right e
    obtain ⟨⟨p,ep,es⟩,hn⟩ := boundary_iff.mp h
    obtain ⟨j,a⟩ := Reclaim.arm f (hb h)
    have ne : j ≠ i := fun eq => (hr _ (eq ▸ a.reads)).elim hn e
    exact ⟨j,.gate p,ne,low a,hn,Or.inr ⟨p,ep,rfl⟩,
      (Reclaim.clear f (hb h)).binary.both a.reads es (by simp)⟩
  choose! t p hn hl ho hin hpair using data
  let D : Barrier C i P B := {
    label := t
    parent := p
    raw := fun g e => (hr g e).imp_right (mem_union_right _)
    not_target := fun {_} => hn _
    mono := fun g hg => (hp _ hg).1
    exit := fun r er g e ng => mem_union_left _ (boundary_iff.mpr ⟨⟨r,er,e⟩,ng⟩)
    outside := ho
    inside := hin
    pair := hpair
    limit := fun g hg r er ne e _ h => (hl g hg).limit (hpair _ hg).left
      (e.symm ▸ (hpair r er).left) ne h
  }
  cases eq : C.outputs 0 with
  | input j =>
    obtain ⟨_,_,hv,_⟩ := f.normal.shift d (hp _ hd).1.pos false
    have hne := hv.output
    rw [eq] at hne
    exact (hne (hv.inputs j)).elim
  | gate g => exact D.exits hi hc eq (fun eg => (hp _ eg).2 eq)

theorem region (hi : i ∈ arcInputs m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (he : P.Nonempty) (hr : ∀ g, Reads C i g → g ∈ P)
    (hp : ∀ g ∈ P, Binary C g ∧ C.outputs 0 ≠ .gate g)
    (hb : boundary C P ⊆ reserved A) :
    m ≤ (boundary C P).card+2 := by
  simpa using intercepted (J:=∅) f hi hc he (fun g e => Or.inl (hr g e)) hp hb (by simp)

end QGCT.Quantum.Escape
