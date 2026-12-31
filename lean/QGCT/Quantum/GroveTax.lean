module

public import QGCT.Quantum.GroveRate

/-!
# Five units at each incoming wire

Scale the mark costs to four units per input. A pure entry has room
for two gate marks and one additional unit. A crowded entry uses one
unit supplied by its own gate.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Grove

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

def tax (A : Finset (Gain C (arcInputs m))) (i : Fin (m*m)) :=
  if i ∈ duplicate A then 1 else if i ∈ premium A then 2 else
    if i ∈ refund A then 3 else if i ∈ scarce A then 4 else 2

lemma tax_max : tax A i ≤ 4 := by unfold tax;split_ifs <;> decide

lemma tax_normal (hs : i ∉ scarce A) : tax A i ≤ 3 := by
  simp only [tax,ite_eq_right hs]
  split_ifs <;> decide

lemma tax_large (h : 2 < tax A i) : 11 < fee A i := by
  unfold tax at h
  unfold fee
  split_ifs at * <;> omega

include f hm hc

lemma tax_after (a : Lone A i g) (hj : j ∈ omitted A) (ne : j ≠ i)
    (he : Tags A j w) (hp : w ∈ parents C (.gate g)) :
    tax A j ≤ 1+(if g ∈ crowded A then 1 else 0) := by
  have h := after_scarce f hm hc a hj ne he hp
  unfold tax
  unfold fee at h
  split_ifs at * <;> omega

lemma tax_pays (hi : i ∈ omitted A) (hw : w ∈ Frontier.layer A 1) (he : Tags A i w) :
    4 ≤ (incidences A w).card * tax A i +
      1*(if i ∈ refund A then 1 else 0)+1*(if i ∈ duplicate A then 1 else 0)+
      1*(if i ∈ premium A then 1 else 0) := by
  have ho := occurs hw
  by_cases hd : i ∈ duplicate A
  · have hr := Pivotal.duplicate_refund f hd
    have hp : i ∈ premium A :=
      mem_premium.mpr ⟨hr,.inl (Pivotal.mem_duplicate.mp hd).2.1⟩
    simp only [tax,ite_eq_left hd,ite_eq_left hr,ite_eq_left hp]
    omega
  by_cases hr : i ∈ refund A
  · simp only [tax,ite_eq_right hd,ite_eq_left hr]
    split <;> omega
  have hp : i ∉ premium A := fun h => hr (mem_premium.mp h).1
  simp only [tax,ite_eq_right hd,ite_eq_right hr,ite_eq_right hp]
  split
  · omega
  next hs =>
    have hne : (incidences A w).card ≠ 1 := by
      intro h
      rw [raw hm hc f hi he hr] at h
      exact hs (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,hr⟩,h⟩)
    omega

include he hi


lemma intake (hw : w ∈ incoming A) :
    (∑ i, if v i ∈ parents C w then tax A i.val else 0) +
      1*(if w ∈ narrow A then 1 else 0) ≤ 5+1*(if w ∈ raw_gates A then 1 else 0) := by
  let S := univ.filter fun i => v i ∈ parents C w
  have hS : S.card ≤ (parents C w).card :=
    card_le_card_of_injOn v (fun _ h => (mem_filter.mp h).2) hi.injOn
  rw [← sum_filter]
  change (∑ i ∈ S, tax A i.val) + _ ≤ _
  by_cases hn : w ∈ narrow A
  · have hg (i) (h : i ∈ S) : tax A i.val ≤ 2 := by
      cases ew : v i with
      | input j =>
        exact False.elim ((mem_filter.mp hn).2 j (ew ▸ (mem_filter.mp h).2))
      | gate g => exact le_of_not_gt fun h => (tax_large h).not_ge ((fee_gate f hm hc i.property (ew ▸ he i)).trans (by decide))
    have hs : S.card ≤ 2 := hS.trans (by
      cases w with
      | input j => simp [parents]
      | gate g => exact card_args C g)
    have := cap hs hg
    rw [ite_eq_left hn]
    omega
  rw [ite_eq_right hn]
  cases w with
  | input a =>
    have h : S.card ≤ 1 := hS.trans (card_singleton _).le
    have := cap h (p := fun i => tax A i.val) (fun _ _ => tax_max)
    omega
  | gate g =>
    have h : S.card ≤ 2 := hS.trans (card_args C g)
    by_cases hu : ∃ i ∈ S, i.val ∈ scarce A
    · obtain ⟨i,hI,hc'⟩ := hu
      have a := Pivotal.lonely f hm hc hc' (he i) hw (mem_filter.mp hI).2
      have h₁ : (S.erase i).card ≤ 1 := by rw [card_erase_of_mem hI];omega
      have h₂ (j) (hj : j ∈ S.erase i) :
          tax A j.val ≤ 1+(if g ∈ crowded A then 1 else 0) := by
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact tax_after f hm hc a j.property (fun e => hne (Subtype.ext e))
          (he j) (mem_filter.mp hj).2
      have hcap := cap h₁ h₂
      have := tax_max (A:=A) (i:=i.val)
      rw [← sum_erase_add _ _ hI]
      simp only [raw_gates,mem_image,Wire.gate.injEq,exists_eq_right]
      split_ifs at hcap ⊢ <;> omega
    push Not at hu
    by_cases hv : ∃ i ∈ S, 2 < tax A i.val
    · obtain ⟨i,hI,hw'⟩ := hv
      have hl := low_refund (refund_of_fee (hu i hI) (tax_large hw'))
      have eg := fee_raw f hm hc i.property (he i) (mem_filter.mp hI).2 (tax_large hw')
      have h₁ : (S.erase i).card ≤ 1 := by rw [card_erase_of_mem hI];omega
      have h₂ (j) (hj : j ∈ S.erase i) : tax A j.val ≤ 2 := by
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact le_of_not_gt fun h' => (tax_large h').not_ge (after_refund f hm hc hl eg
          j.property (fun e => hne (Subtype.ext e)) (hu j hj) (he j) (mem_filter.mp hj).2)
      have := cap h₁ h₂
      have := tax_normal (hu i hI)
      rw [← sum_erase_add _ _ hI]
      omega
    push Not at hv
    have := cap h hv
    omega


end QGCT.Quantum.Grove
