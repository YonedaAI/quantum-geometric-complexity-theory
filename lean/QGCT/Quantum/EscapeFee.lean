module

public import QGCT.Quantum.EscapePrice
public import QGCT.Quantum.PivotalBoundary

/-!
# Charging marked inputs with the additional exit credits

Work in doubled units. An ordinary reader credit is eight, and a guaranteed additional exit is worth four. A label of incidence at least two that has no refund can use eleven per incidence.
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

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


def fee (A : Finset (Gain C (arcInputs m))) (i : Fin (m*m)) :=
  if i ∈ duplicate A then 2 else if i ∈ premium A then 10 else
    if i ∈ refund A then 14 else if i ∈ scarce A then 22 else 11

lemma fee_max : fee A i ≤ 22 := by unfold fee;split_ifs <;> decide

lemma fee_normal (hs : i ∉ scarce A) : fee A i ≤ 14 := by
  simp only [fee,ite_eq_right hs]
  split_ifs <;> decide

lemma fee_shared (hs : i ∉ scarce A) (hl : Low C j) (ne : j ≠ i)
    (hi : Reads C i g) (hj : Reads C j g) : fee A i ≤ 11 := by
  by_cases hr : i ∈ refund A
  · have he : i ∈ premium A := mem_premium.mpr ⟨hr,Or.inr ⟨j,g,ne,hl,hi,hj⟩⟩
    simp only [fee,ite_eq_left he]
    split <;> decide
  simp only [fee,ite_eq_right hr,ite_eq_right hs]
  split_ifs <;> decide

include f hm hc

lemma fee_gate (hi : i ∈ omitted A) (he : Tags A i (.gate g)) : fee A i ≤ 10 := by
  rcases he with ⟨_,he⟩|he
  swap
  · contradiction
  rw [Marks] at he
  obtain ⟨r,hr,hn⟩ := extra_stem hc (hamiltonian_resilient (by omega))
    f he.1 (info hi).2.1
  have h : i ∈ premium A := mem_premium.mpr
    ⟨mem_refund.mpr ⟨hi,r,hr,hn,.inl he.1⟩,.inl he.1⟩
  simp only [fee,ite_eq_left h]
  split <;> decide

lemma fee_pays (hi : i ∈ omitted A) (hw : w ∈ Frontier.layer A 1) (he : Tags A i w) :
    22 ≤ (incidences A w).card * fee A i +
      8*(if i ∈ refund A then 1 else 0)+8*(if i ∈ duplicate A then 1 else 0)+
      4*(if i ∈ premium A then 1 else 0) := by
  have ho := occurs hw
  by_cases hd : i ∈ duplicate A
  · have hr := Pivotal.duplicate_refund f hd
    have hp : i ∈ premium A :=
      mem_premium.mpr ⟨hr,.inl (Pivotal.mem_duplicate.mp hd).2.1⟩
    simp only [fee,ite_eq_left hd,ite_eq_left hr,ite_eq_left hp]
    omega
  by_cases hr : i ∈ refund A
  · simp only [fee,ite_eq_right hd,ite_eq_left hr]
    split <;> omega
  have hp : i ∉ premium A := fun h => hr (mem_premium.mp h).1
  simp only [fee,ite_eq_right hd,ite_eq_right hr,ite_eq_right hp]
  split
  · omega
  next hs =>
    have hne : (incidences A w).card ≠ 1 := by
      intro h
      rw [raw hm hc f hi he hr] at h
      exact hs (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,hr⟩,h⟩)
    omega

end QGCT.Quantum.Escape
