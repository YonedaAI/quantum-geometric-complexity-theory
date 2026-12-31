module

public import QGCT.Quantum.PinCutSpecial

/-!
# A budget of twenty-four units per incoming wire

Outside the exceptional set, at most one charge exceeds ten. If a terminal gate needs six of the available units, at most one of its two gate marks exceeds eight, except where a spare direct reader covers the difference.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.PinCut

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


lemma first_excess {α : Type} {S : Finset α} {p : α → ℕ} {a b : ℕ}
    (hs : S.card ≤ 2) (ha : ∀ i ∈ S, p i ≤ a)
    (hb : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b < p i → p j ≤ b) (h : b ≤ a) :
    (∑ i ∈ S, p i) ≤ a+b := by
  by_cases hn : ∃ i ∈ S, b < p i
  · obtain ⟨i,hi,ei⟩ := hn
    have h₁ : (S.erase i).card ≤ 1 := by rw [card_erase_of_mem hi];omega
    have h₂ (j) (hj : j ∈ S.erase i) : p j ≤ b :=
      hb i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm ei
    have := cap h₁ h₂
    have := ha i hi
    rw [← sum_erase_add _ _ hi]
    omega
  push Not at hn
  have := cap hs hn
  omega

include f hm hc in
lemma expensive (h : i ∈ omitted A) (e : Tags A i w)
    (hp : w ∈ parents C (.gate g)) (hf : 10 < fee A i) : Reads C i g := by
  cases w with
  | input l =>
    obtain rfl := raw_eq e
    exact hp
  | gate d => exact False.elim (hf.not_ge (fee_gate f hm hc h e))

include f hm hc he hi

lemma intake (k t : ℕ) (hw : w ∈ incoming A) :
    (∑ i, if v i ∈ parents C w then fee A i.val else 0) +
      6*(if w ∈ billable A k t then 1 else 0) ≤
    24+6*(if w ∈ raw_gates A then 1 else 0)+6*(if w ∈ special A then 1 else 0)+
      2*(if w ∈ priority A k t then 1 else 0) := by
  by_cases hn : w ∈ special A
  · have h := Escape.intake f hm hc v he hi hw
    have : (if w ∈ billable A k t then 1 else 0) ≤ (if w ∈ narrow A then 1 else 0) := by
      split
      next e => rw [ite_eq_left (mem_filter.mp e).1]
      exact Nat.zero_le _
    rw [ite_eq_left hn]
    omega
  have nr : w ∉ raw_gates A := fun e => hn (raw_sub e)
  rw [ite_eq_right hn,ite_eq_right nr,← sum_filter]
  let S := univ.filter fun i => v i ∈ parents C w
  have hS : S.card ≤ (parents C w).card :=
    card_le_card_of_injOn v (fun _ h => (mem_filter.mp h).2) hi.injOn
  change (∑ i ∈ S, fee A i.val) + _ ≤ _
  cases w with
  | input a =>
    have h : S.card ≤ 1 := hS.trans (card_singleton _).le
    have : Wire.input a ∉ billable A k t := by
      intro h
      obtain ⟨_,_,e⟩ := (mem_filter.mp h).2
      contradiction
    rw [ite_eq_right this]
    have := cap h (p := fun i => fee A i.val) (fun _ _ => fee_max)
    omega
  | gate g =>
    have h : S.card ≤ 2 := hS.trans (card_args C g)
    have entry (i) (e : i ∈ S) : v i ∈ parents C (.gate g) := (mem_filter.mp e).2
    by_cases hb : Wire.gate g ∈ billable A k t
    · rw [ite_eq_left hb]
      have hg (i) (e : i ∈ S) : fee A i.val ≤ 10 := by
        cases ew : v i with
        | input j =>
          exact False.elim ((mem_filter.mp (mem_filter.mp hb).1).2 j (ew ▸ entry i e))
        | gate r => exact fee_gate f hm hc i.property (ew ▸ he i)
      by_cases hp : Wire.gate g ∈ priority A k t
      · have := cap h hg
        rw [ite_eq_left hp]
        omega
      have h₂ (i) (ei : i ∈ S) (j) (ej : j ∈ S) (ne : i ≠ j) (fi : 8 < fee A i.val) :
          fee A j.val ≤ 8 := by
        by_contra! fj
        have hc' : g ∈ clashes A := mem_filter.mpr ⟨mem_univ _,i.val,j.val,
          fun e => ne (Subtype.ext e),gate_private hb hp i.property (he i) (entry i ei) fi,
          gate_private hb hp j.property (he j) (entry j ej) fj⟩
        exact hn (mem_union_right _ (mem_image_of_mem _ hc'))
      have := first_excess h hg h₂ (by decide)
      omega
    rw [ite_eq_right hb]
    by_cases hu : ∃ i ∈ S, i.val ∈ scarce A
    · obtain ⟨i,hI,hc'⟩ := hu
      have a := Pivotal.lonely f hm hc hc' (he i) hw (entry i hI)
      have h₁ : (S.erase i).card ≤ 1 := by rw [card_erase_of_mem hI];omega
      have h₂ (j) (hj : j ∈ S.erase i) : fee A j.val ≤ 2 := by
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        have := after_scarce f hm hc a j.property (fun e => hne (Subtype.ext e))
          (he j) (entry j hj)
        rw [ite_eq_right (show g ∉ crowded A from fun h => nr (mem_image_of_mem _ h))] at this
        omega
      have := cap h₁ h₂
      have := fee_max (A:=A) (i:=i.val)
      rw [← sum_erase_add _ _ hI]
      omega
    push Not at hu
    have h₂ (i) (ei : i ∈ S) (j) (ej : j ∈ S) (ne : i ≠ j) (fi : 10 < fee A i.val) :
        fee A j.val ≤ 10 := by
      by_contra! fj
      exact hn (many_raw hw i.property j.property (fun e => ne (Subtype.ext e))
        (expensive f hm hc i.property (he i) (entry i ei) fi)
        (expensive f hm hc j.property (he j) (entry j ej) fj) fi fj)
    have := first_excess h (fun i e => fee_normal (hu i e)) h₂ (by decide)
    omega

end QGCT.Quantum.PinCut
