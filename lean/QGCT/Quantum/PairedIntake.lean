module

public import QGCT.Quantum.PairedCost

/-!
# Four charges per incoming wire with explicit exceptions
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

open QGCT.Quantum.Pivotal (raw_gates cap)

variable (v : ↥(omitted A) → Wire (m*m) C.size)
  (he : ∀ i, Tags A i.val (v i)) (hi : Function.Injective v)

open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

variable (ht : 2*(k+1)^t+2 < m)

def raw_paid (A : Finset (Gain C (arcInputs m))) :=
  (paid A).image (Wire.gate (inputCount:=m*m))

include f hm hc he hi ht

lemma intake (hw : w ∈ incoming A) :
    (∑ i, if v i ∈ parents C w then levy A k t i.val else 0) +
      1*(if w ∈ narrow A then 1 else 0) ≤ 4+2*(if w ∈ raw_gates A then 1 else 0)+
        1*(if w ∈ raw_paid A then 1 else 0)+1*(if w ∈ waiver A then 1 else 0) := by
  by_cases hwa : w ∈ waiver A
  · have hh := Grove.intake f hm hc v he hi hw
    have h : (∑ i, if v i ∈ parents C w then levy A k t i.val else 0) ≤
        (∑ i, if v i ∈ parents C w then Grove.tax A i.val else 0) :=
      sum_le_sum fun _ _ => by split <;> [exact levy_le;exact le_rfl]
    rw [ite_eq_left hwa]
    omega
  let S := univ.filter fun i => v i ∈ parents C w
  have hS : S.card ≤ (parents C w).card :=
    card_le_card_of_injOn v (fun _ h => (mem_filter.mp h).2) hi.injOn
  rw [← sum_filter]
  change (∑ i ∈ S, levy A k t i.val) + _ ≤ _
  by_cases hn : w ∈ narrow A
  · have hg (i) (h : i ∈ S) : levy A k t i.val ≤ 1 := by
      cases ew : v i with
      | input j =>
        exact False.elim ((mem_filter.mp hn).2 j (ew ▸ (mem_filter.mp h).2))
      | gate g => exact gate_le i.property (ew ▸ he i)
    have hs : S.card ≤ 2 := hS.trans (by
      cases w with
      | input j => simp [parents]
      | gate g => exact card_args C g)
    have := cap hs hg
    split_ifs <;> omega
  rw [ite_eq_right hn]
  cases w with
  | input a =>
    have h : S.card ≤ 1 := hS.trans (card_singleton _).le
    have := cap h (p := fun i => levy A k t i.val) (fun _ _ => levy_le.trans Grove.tax_max)
    omega
  | gate g =>
    have h : S.card ≤ 2 := hS.trans (card_args C g)
    by_cases hu : ∃ i ∈ S, 2 < levy A k t i.val
    · obtain ⟨i,hI,hc'⟩ := hu
      have h₁ : (S.erase i).card ≤ 1 := by rw [card_erase_of_mem hI];omega
      have h₂ (j) (hj : j ∈ S.erase i) :
          levy A k t j.val ≤ (if i.val ∈ scarce A then 0 else 1) +
            2*(if g ∈ crowded A then 1 else 0) + (if g ∈ paid A then 1 else 0) := by
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact other_charge f hm hc ht hw hwa i.property j.property
          (fun e => hne (Subtype.ext e.symm)) (he i) (he j) (mem_filter.mp hI).2
          (mem_filter.mp hj).2 hc'
      have hcap := cap h₁ h₂
      have := first_price (A:=A) i.val k t
      rw [← sum_erase_add _ _ hI]
      simp only [raw_gates,raw_paid,mem_image,Wire.gate.injEq,exists_eq_right]
      omega
    push Not at hu
    have := cap h hu
    omega

end QGCT.Quantum.Paired
