module

public import QGCT.Quantum.EscapeBilling

/-!
# Accounting by the two parents of an incoming wire

The narrow inputs have no raw parent and therefore carry only inexpensive gate marks. Their six-unit allowance absorbs the terminal exceptions of the outer slot count.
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

open QGCT.Quantum.Pivotal (raw_gates cap)

variable (v : ↥(omitted A) → Wire (m*m) C.size)
  (he : ∀ i, Tags A i.val (v i)) (hi : Function.Injective v)

include f hm hc he hi


lemma intake (hw : w ∈ incoming A) :
    (∑ i, if v i ∈ parents C w then fee A i.val else 0) +
      6*(if w ∈ narrow A then 1 else 0) ≤ 27+6*(if w ∈ raw_gates A then 1 else 0) := by
  let S := univ.filter fun i => v i ∈ parents C w
  have hS : S.card ≤ (parents C w).card :=
    card_le_card_of_injOn v (fun _ h => (mem_filter.mp h).2) hi.injOn
  rw [← sum_filter]
  change (∑ i ∈ S, fee A i.val) + _ ≤ _
  by_cases hn : w ∈ narrow A
  · have hg (i) (h : i ∈ S) : fee A i.val ≤ 10 := by
      cases ew : v i with
      | input j =>
        exact False.elim ((mem_filter.mp hn).2 j (ew ▸ (mem_filter.mp h).2))
      | gate g => exact fee_gate f hm hc i.property (ew ▸ he i)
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
    have := cap h (p := fun i => fee A i.val) (fun _ _ => fee_max)
    omega
  | gate g =>
    have h : S.card ≤ 2 := hS.trans (card_args C g)
    by_cases hu : ∃ i ∈ S, i.val ∈ scarce A
    · obtain ⟨i,hI,hc'⟩ := hu
      have a := Pivotal.lonely f hm hc hc' (he i) hw (mem_filter.mp hI).2
      have h₁ : (S.erase i).card ≤ 1 := by rw [card_erase_of_mem hI];omega
      have h₂ (j) (hj : j ∈ S.erase i) :
          fee A j.val ≤ 2+9*(if g ∈ crowded A then 1 else 0) := by
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact after_scarce f hm hc a j.property (fun e => hne (Subtype.ext e))
          (he j) (mem_filter.mp hj).2
      have hcap := cap h₁ h₂
      have := fee_max (A:=A) (i:=i.val)
      rw [← sum_erase_add _ _ hI]
      simp only [raw_gates,mem_image,Wire.gate.injEq,exists_eq_right]
      split_ifs at hcap ⊢ <;> omega
    push Not at hu
    by_cases hv : ∃ i ∈ S, 11 < fee A i.val
    · obtain ⟨i,hI,hw'⟩ := hv
      have hl := low_refund (refund_of_fee (hu i hI) hw')
      have eg := fee_raw f hm hc i.property (he i) (mem_filter.mp hI).2 hw'
      have h₁ : (S.erase i).card ≤ 1 := by rw [card_erase_of_mem hI];omega
      have h₂ (j) (hj : j ∈ S.erase i) : fee A j.val ≤ 11 := by
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact after_refund f hm hc hl eg j.property (fun e => hne (Subtype.ext e))
          (hu j hj) (he j) (mem_filter.mp hj).2
      have := cap h₁ h₂
      have := fee_normal (hu i hI)
      rw [← sum_erase_add _ _ hI]
      omega
    push Not at hv
    have := cap h hv
    omega

end QGCT.Quantum.Escape
