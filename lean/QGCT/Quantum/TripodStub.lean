module

public import QGCT.Quantum.TripodSpecial

/-!
# Recovering the cost of a blocked successor

An incoming gate with one raw operand and one output from a direct reader of a gate operand has at most one omitted mark. It therefore has four units of slack.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))

open QGCT.Quantum.Pivotal (raw_gates cap)

variable (v : ↥(omitted A) → Wire (m*m) C.size)
  (he : ∀ i, Tags A i.val (v i)) (hi : Function.Injective v)

open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut
def stubs (A : Finset (Gain C (arcInputs m))) :=
  (incoming A).filter fun w => ∃ i j g r, w = .gate g ∧ Reads C j g ∧
    i ∈ selected A ∧ Reads C i r ∧ Feeds C r g ∧ ∃ y, Feeds C y r

include he hi in
lemma stub_count (h : w ∈ stubs A) :
    (∑ i, if v i ∈ parents C w then charge A i.val else 0) ≤ 30 ∧
      w ∉ billable A k t := by
  obtain ⟨i,j,g,r,rfl,ej,si,ei,eg,y,ey⟩ := (mem_filter.mp h).2
  refine ⟨?_,fun h => (mem_filter.mp (mem_filter.mp h).1).2 _ ej⟩
  let S := univ.filter fun i => v i ∈ parents C (.gate g)
  have hv (a) (ha : a ∈ S) : v a = .input j := by
    rcases other ej eg (by intro h;contradiction) (mem_filter.mp ha).2 with e|e
    · exact e
    have hx : Tags A a.val (.gate r) := e ▸ he a
    rcases hx with ⟨_,hx⟩|hx
    swap
    · contradiction
    rw [Marks] at hx
    rcases other ei ey (by intro h;contradiction) hx.2 with hh|hh
    · exact False.elim ((info a.property).2.1 ((Wire.input.inj hh).symm ▸ si))
    contradiction
  have hs : S.card ≤ 1 := card_le_one.mpr fun a ha b hb => hi ((hv a ha).trans (hv b hb).symm)
  rw [← sum_filter]
  have := cap hs (p:=fun i => charge A i.val) fun _ _ => charge_max
  change (∑ i ∈ S, charge A i.val) ≤ 30
  omega

include f hm hc in
lemma expensive (h : i ∈ omitted A) (e : Tags A i w)
    (hp : w ∈ parents C (.gate g)) (hf : 14 < charge A i) : Reads C i g := by
  cases w with
  | input l =>
    obtain rfl := raw_eq e
    exact hp
  | gate d => exact False.elim (hf.not_ge (charge_gate f hm hc h e))

end QGCT.Quantum.Tripod
