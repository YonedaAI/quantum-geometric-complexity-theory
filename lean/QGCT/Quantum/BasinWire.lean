module

public import QGCT.Quantum.BasinPrice

/-!
# Fifty-four units at each incoming wire
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Basin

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

open QGCT.Quantum.Tripod (stubs)

include he hi in
lemma stub_count (h : w ∈ stubs A) :
    (∑ i, if v i ∈ parents C w then charge A i.val else 0) ≤ 46 ∧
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
  change (∑ i ∈ S, charge A i.val) ≤ 46
  omega

include f hm hc he hi

lemma intake (k t : ℕ) (hw : w ∈ incoming A) :
    (∑ i, if v i ∈ parents C w then charge A i.val else 0) +
      12*(if w ∈ billable A k t then 1 else 0)+8*(if w ∈ stubs A then 1 else 0) ≤
    54+12*(if w ∈ raw_gates A then 1 else 0)+12*(if w ∈ special A then 1 else 0)+
      2*(if w ∈ priority A k t then 1 else 0) := by
  by_cases hu : w ∈ stubs A
  · obtain ⟨hh,hb⟩ := stub_count (k:=k) (t:=t) v he hi hu
    rw [ite_eq_left hu,ite_eq_right hb]
    omega
  rw [ite_eq_right hu,Nat.mul_zero,Nat.add_zero,← sum_filter]
  let S := univ.filter fun i => v i ∈ parents C w
  have hS : S.card ≤ (parents C w).card :=
    card_le_card_of_injOn v (fun _ h => (mem_filter.mp h).2) hi.injOn
  change (∑ i ∈ S, charge A i.val) + _ ≤ _
  cases w with
  | input a =>
    have h : S.card ≤ 1 := hS.trans (card_singleton _).le
    have : Wire.input a ∉ billable A k t := by
      intro h
      obtain ⟨_,_,e⟩ := (mem_filter.mp h).2
      contradiction
    rw [ite_eq_right this]
    have := cap h (p := fun i => charge A i.val) (fun _ _ => charge_max)
    omega
  | gate g =>
    have h : S.card ≤ 2 := hS.trans (card_args C g)
    have entry (i) (e : i ∈ S) : v i ∈ parents C (.gate g) := (mem_filter.mp e).2
    by_cases hb : Wire.gate g ∈ billable A k t
    · rw [ite_eq_left hb]
      have hg (i) (e : i ∈ S) : charge A i.val ≤ 22 := by
        cases ew : v i with
        | input j =>
          exact False.elim ((mem_filter.mp (mem_filter.mp hb).1).2 j (ew ▸ entry i e))
        | gate r => exact charge_gate f hm hc i.property (ew ▸ he i)
      by_cases hn : Wire.gate g ∈ special A
      · have := cap h hg
        rw [ite_eq_left hn]
        omega
      by_cases hp : Wire.gate g ∈ priority A k t
      · have := cap h hg
        rw [ite_eq_left hp]
        omega
      have h₂ (i) (ei : i ∈ S) (j) (ej : j ∈ S) (ne : i ≠ j) (fi : 20 < charge A i.val) :
          charge A j.val ≤ 20 := by
        by_contra! fj
        have hc' : g ∈ clashes A := mem_filter.mpr ⟨mem_univ _,i.val,j.val,
          fun e => ne (Subtype.ext e),Tripod.gate_private hb hp i.property (he i) (entry i ei) (elevated fi),
          Tripod.gate_private hb hp j.property (he j) (entry j ej) (elevated fj)⟩
        exact hn (mem_union_right _ (mem_image_of_mem _ hc'))
      have := first_excess h hg h₂ (by decide)
      omega
    rw [ite_eq_right hb]
    by_cases hu : ∃ i ∈ S, i.val ∈ scarce A
    · obtain ⟨i,hI,hc'⟩ := hu
      have a := Pivotal.lonely f hm hc hc' (he i) hw (entry i hI)
      have h₁ : (S.erase i).card ≤ 1 := by rw [card_erase_of_mem hI];omega
      have h₂ (j) (hj : j ∈ S.erase i) :
          charge A j.val ≤ 8+15*(if g ∈ crowded A then 1 else 0) := by
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact after_scarce f hm hc a j.property (fun e => hne (Subtype.ext e))
          (he j) (entry j hj)
      have hcap := cap h₁ h₂
      have := charge_max (A:=A) (i:=i.val)
      rw [← sum_erase_add _ _ hI]
      by_cases hcr : g ∈ crowded A
      · have hr : Wire.gate g ∈ raw_gates A := mem_image_of_mem _ hcr
        rw [ite_eq_left hr,ite_eq_left (raw_sub hr)]
        rw [ite_eq_left hcr] at hcap
        omega
      rw [ite_eq_right hcr] at hcap
      omega
    push Not at hu
    by_cases hn : Wire.gate g ∈ special A
    · have := cap h (p:=fun i => charge A i.val) fun i e => charge_normal (hu i e)
      rw [ite_eq_left hn]
      omega
    have h₂ (i) (ei : i ∈ S) (j) (ej : j ∈ S) (ne : i ≠ j) (fi : 22 < charge A i.val) :
        charge A j.val ≤ 22 := by
      by_contra! fj
      exact hn (Tripod.many_raw hw i.property j.property (fun e => ne (Subtype.ext e))
        (Tripod.expensive f hm hc i.property (he i) (entry i ei) (costly fi))
        (Tripod.expensive f hm hc j.property (he j) (entry j ej) (costly fj)) (costly fi) (costly fj))
    have := first_excess h (fun i e => charge_normal (hu i e)) h₂ (by decide)
    omega



end QGCT.Quantum.Basin
