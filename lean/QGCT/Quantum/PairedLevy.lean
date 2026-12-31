module

public import QGCT.Quantum.PairedRate

/-!
# Mark charges with one unit for a gate and four per wire
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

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


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

variable {d u y : Fin C.size} {l : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

def levy (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (i : Fin (m*m)) :=
  if i ∈ strong A k t then 0 else if i ∈ handled A then 1 else Grove.tax A i

lemma levy_le : levy A k t i ≤ Grove.tax A i := by
  unfold levy Grove.tax
  split_ifs <;> decide

lemma gate_le (hi : i ∈ omitted A) (he : Tags A i (.gate g)) :
    levy A k t i ≤ 1 := by
  rcases he with ⟨_,h⟩|h
  swap
  · contradiction
  rw [Marks] at h
  by_cases hd : i ∈ duplicate A
  · exact levy_le.trans (by rw [Grove.tax,ite_eq_left hd])
  have hh : i ∈ handled A := mem_filter.mpr ⟨hi,h.1,hd⟩
  rw [levy,ite_eq_left hh]
  split <;> decide

include f hm hc

lemma pays (hi : i ∈ omitted A) (hw : w ∈ Frontier.layer A 1) (he : Tags A i w) :
    4 ≤ (incidences A w).card * levy A k t i +
      1*(if i ∈ refund A then 1 else 0)+1*(if i ∈ duplicate A then 1 else 0)+
      1*(if i ∈ premium A then 1 else 0)+1*(if i ∈ strong A k t then 1 else 0)+
      1*(if i ∈ handled A then 1 else 0) := by
  have hs := occurs hw
  by_cases hv : i ∈ strong A k t
  · obtain ⟨hp,hd,_⟩ := mem_filter.mp hv
    have hr := (mem_premium.mp hp).1
    simp only [ite_eq_left hd,ite_eq_left hp,ite_eq_left hr,ite_eq_left hv]
    omega
  rw [levy,ite_eq_right hv]
  by_cases hh : i ∈ handled A
  · have st := (mem_filter.mp hh).2.1
    obtain ⟨r,hr,hn⟩ := extra_stem hc (hamiltonian_resilient (by omega))
      f st (info hi).2.1
    have h : i ∈ refund A := mem_refund.mpr ⟨hi,r,hr,hn,Or.inl st⟩
    have hp : i ∈ premium A := mem_premium.mpr ⟨h,Or.inl st⟩
    simp only [ite_eq_left hh,ite_eq_left h,ite_eq_left hp,mul_one]
    omega
  rw [ite_eq_right hh]
  have := Grove.tax_pays f hm hc hi hw he
  omega

omit hm hc in
lemma dry_entry (hw : Wire.gate g ∈ incoming A) (hn : Wire.gate g ∉ waiver A)
    (i j) (ne : i ≠ j) (ei : Reads C i g) (ej : Reads C j g) (ng : g ∉ crowded A) :
    g ∈ paid A := by
  have he : Wire.gate g ∈ externalWires A :=
    Classical.byContradiction fun he => hn (mem_union_left _ (mem_sdiff.mpr ⟨hw,he⟩))
  obtain ⟨p,hp,e⟩ := mem_biUnion.mp (mem_sdiff.mp he).1
  have hs : p ∈ spent A :=
    Classical.byContradiction fun hs => hn (mem_union_right _
      (mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hp,hs⟩,e⟩))
  have hg : g ∉ reserved A := by
    intro h
    obtain ⟨l,a⟩ := Reclaim.arm f h
    exact (a.clear.gate e).outside hs
  have hsp : g ∉ spent A := fun h => (mem_sdiff.mp he).2 (gate_inside.mpr (spent_sub _ h))
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨mem_compl.mpr hg,hsp⟩,ng⟩,?_⟩,hw⟩
  intro r er
  rcases other ei ej (fun h => ne (Wire.input.inj h)) er with h|h <;> contradiction

end QGCT.Quantum.Paired
