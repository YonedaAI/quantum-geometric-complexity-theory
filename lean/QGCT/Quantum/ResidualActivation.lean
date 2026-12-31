module

public import QGCT.Quantum.ResidualFrame

/-!
# Outgoing guards for shared change witnesses

A slot whose physical source is absent can charge more than one
signal. With K exposed predecessors per inactive gate, the sum of
the new expenses across all signals is still at most 2G K.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {π : BitString n → Prop}
    (D : Frame C A π)
    {w : Wire n C.size}

open scoped Classical

def sources : Wire n C.size → Finset (Wire n C.size)
  | .input i => {.input i}
  | .gate g => if g ∈ D.live then {.gate g} else D.cause g

def slots (w : Wire n C.size) := univ.filter fun p : C.Slot => w ∈ D.sources (C.slotWire p)

def shield (w : Wire n C.size) := (D.slots w).biUnion fun p => D.context p.1

def expense (w : Wire n C.size) := (D.slots w).card

lemma shield_free : Disjoint (D.shield w) D.active := by
  apply disjoint_left.mpr
  intro i hi ha
  obtain ⟨p,_,hp⟩ := mem_biUnion.mp hi
  exact disjoint_left.mp (D.free _ ) hp ha

lemma bill (p : C.Slot) (h : w ∈ D.sources (C.slotWire p)) :
    D.context p.1 ⊆ D.shield w :=
  fun _ h' => mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,h⟩,h'⟩

lemma shield_card (hb : D.Bound P) (w : Wire n C.size) :
    (D.shield w).card ≤ D.expense w * P :=
  Scope.Masking.Anchors.union_cost fun p _ => hb p.1

lemma sources_size (hb : D.bounded K) (hk : 1 ≤ K) (w : Wire n C.size) :
    (D.sources w).card ≤ K := by
  cases w with
  | input i => simpa [sources]
  | gate g =>
    rw [sources]
    split
    · simpa
    exact hb g

lemma expense_sum (hb : D.bounded K) (hk : 1 ≤ K) :
    (∑ i, D.expense (.input i)) + (∑ g, D.expense (.gate g)) ≤ 2*C.size*K := by
  have h : (∑ w, D.expense w) = ∑ p : C.Slot, (D.sources (C.slotWire p)).card := by
    simp only [expense,slots,card_filter]
    rw [sum_comm]
    simp
  rw [← Equiv.sum_comp (Wire.equiv n C.size).symm,Fintype.sum_sum_type] at h
  exact h.trans_le ((sum_le_sum (fun p _ => D.sources_size hb hk (C.slotWire p))).trans
    (by simpa using Nat.mul_le_mul_right K (total_slots C)))

variable {x y : BitString n} {g : Fin C.size}

abbrev sig (C : Circuit signature n 1) (g : Fin C.size) (x : BitString n) :=
  traceAt C x (.gate g)

structure Shielded (x y : BitString n) (g : Fin C.size) : Prop where
  raw : ∀ i, x i ≠ y i → Fixed x D.z (D.shield (.input i))
  gate : ∀ h ∈ D.live, h < g → sig C h x ≠ sig C h y → Fixed x D.z (D.shield (.gate h))

lemma activate {x y : BitString n} (px : π x) (py : π y)
    (hv : Varies x y D.active) (g : Fin C.size)
    (hs : D.Shielded x y g) (he : sig C g x ≠ sig C g y) :
    Fixed x D.z (D.context g) := by
  obtain ⟨a,h⟩ := Scope.Masking.Anchors.changed_slot he
  let p : C.Slot := ⟨g,a⟩
  change traceAt C x (C.slotWire p) ≠ traceAt C y (C.slotWire p) at h
  suffices hz : ∃ w ∈ D.sources (C.slotWire p), Fixed x D.z (D.shield w) by
    obtain ⟨w,hw,hz⟩ := hz
    exact fun i hi => hz i (D.bill p hw hi)
  cases hw : C.slotWire p with
  | input i =>
    rw [hw] at h
    exact ⟨_,mem_singleton_self _,hs.raw i h⟩
  | gate u =>
    rw [hw] at h
    have hu : u < g := C.program.lt_of_lines_wires_eq_gate _ _ _ hw
    by_cases hl : u ∈ D.live
    · rw [sources,ite_eq_left hl]
      exact ⟨_,mem_singleton_self _,hs.gate u hl hu h⟩
    have hs' : D.Shielded x y u :=
      ⟨hs.raw,fun v hv' ht => hs.gate v hv' (ht.trans hu)⟩
    have hx := activate px py hv u hs' h
    obtain ⟨w,hd,hw'⟩ := D.changed px py hv hx h
    rw [sources,ite_eq_right hl]
    refine ⟨w,hd,?_⟩
    cases w with
    | input i => exact hs.raw i hw'
    | gate v =>
      have hh := D.earlier _ _ hd
      exact hs.gate v hh.1 (hh.2.trans hu) hw'
termination_by g.val
decreasing_by exact hu

lemma honest (px : π x) (py : π y) (hv : Varies x y D.active) (hg : g ∈ D.live)
    (hs : D.Shielded x y g) (he : sig C g x ≠ sig C g y) :
    ∃ w ∈ (D.form g).deps, traceAt C x w ≠ traceAt C y w := by
  have hx := D.activate px py hv _ hs he
  by_contra! h
  exact he ((D.explain _ hg _ px hx).symm.trans (((D.form g).congr_eval h).trans
    (D.explain _ hg _ py (D.fixed_other hv hx))))

lemma control {i : Fin n} (hb : g ∈ D.binary) (hi : Wire.input i ∈ (D.form g).deps) :
    ∃ b, ∀ x y : BitString n, π x → π y → Fixed x D.z (D.context g) → Fixed y D.z (D.context g) →
      x i = b → y i = b → sig C g x = sig C g y := by
  obtain ⟨b,c,h⟩ := Form.force (D.mem_binary.mp hb) hi
  have force (u : BitString n) (pu : π u) (hu : Fixed u D.z (D.context g)) (he : u i = b) :
      sig C g u = c := by
    let f := fun p => Atom.fixed (W:=Wire n C.size) (traceAt C u p)
    have hf : f (.input i) = .fixed b := congrArg Atom.fixed he
    have hval := (D.form g).eval_subst f (traceAt C u)
    rw [h f hf] at hval
    exact (D.explain _ (D.binary_subset hb) _ pu hu).symm.trans hval.symm
  exact ⟨b,fun x y px py hx hy h₁ h₂ => (force x px hx h₁).trans (force y py hy h₂).symm⟩

lemma out_change {f : BooleanFunction n} (hc : C.Computes interpretation (single f))
    (h : f x ≠ f y) : sig C D.out x ≠ sig C D.out y := by
  unfold sig
  rw [← D.output]
  change C.eval interpretation x 0 ≠ C.eval interpretation y 0
  rw [hc,hc,single_apply,single_apply]
  exact h

end Frame

end QGCT.Quantum.Residual
