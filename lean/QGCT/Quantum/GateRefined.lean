module

public import QGCT.Quantum.GatePrices

/-!
# A stronger size bound from three-bit resilience

Sum the local prices in two ways. Every protected variable supplies ten
units, every gate can absorb six, and the final readout absorbs six.
The charge assigned to a slot depends on both ends of its wire.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}

namespace Unbranched

def supplied (C : Circuit signature n 1) (E : Finset (Fin n)) (w : Wire n C.size) : ℕ :=
  (∑ p with C.slotWire p = w, price C E p) + if w = C.outputs 0 then 6 else 0

lemma sum_supplied (C : Circuit signature n 1) (E : Finset (Fin n)) :
    (∑ i, supplied C E (.input i)) + (∑ g, supplied C E (.gate g)) =
      (∑ g, ∑ a, price C E ⟨g, a⟩) + 6 := by
  calc
    _ = ∑ w, supplied C E w := by
      rw [← Equiv.sum_comp (Wire.equiv n C.size).symm, Fintype.sum_sum_type]
      rfl
    _ = _ := by
      simp only [supplied, sum_add_distrib, sum_fiberwise, Fintype.sum_ite_eq', Fintype.sum_sigma]

lemma input_supplied (hc : C.Computes interpretation (single f)) (hf : Resilient f E 3)
    (he : 1 < E.card) {i : Fin n} (hi : i ∈ E) : 10 ≤ supplied C E (.input i) := by
  obtain ⟨g, hg⟩ := output_gate hc (hf.mono (by decide)) he
  have hno : Wire.input i ≠ C.outputs 0 := by rw [hg]; simp
  have h := input_used hc hf hi
  have hsum := sum_congr (s₁ := univ.filter fun p => C.slotWire p = .input i) rfl
    (f := price C E) (g := fun _ => rawPrice C E i)
    (fun p hp => price_input (mem_filter.mp hp).2)
  rw [supplied, ite_eq_right hno, add_zero, hsum, sum_const, smul_eq_mul,
    ← C.outDeg_eq_card_filter, rawPrice]
  simp only [uses, ite_eq_right hno, add_zero, hi, true_and] at h ⊢
  split <;> omega

lemma branch_supplied (hc : C.Computes interpretation (single f)) (hf : Resilient f E 3)
    {g : Fin C.size} (hw : Carries C E (.gate g)) (hu : uses C (.gate g) = 2)
    {p q : C.Slot} (hp : C.slotWire p = .gate g) (hq : C.slotWire q = .gate g)
    (hne : p ≠ q) : 6 ≤ price C E p + price C E q := by
  have hb : 2 = 2 ∧ Carries C E (.gate g) := ⟨rfl, hw⟩
  rw [price_gate hp, price_gate hq, gatePrice, gatePrice, hu, ite_eq_left hb, ite_eq_left hb]
  by_cases ht : Target C p
  · have hd := no_second_direct hc (hf.mono (by decide)) hw hu hp hq hne ht
    have hn : ¬Target C q := fun ⟨i, hi, _⟩ => hd ⟨i, hi⟩
    simp [branchPrice, ht, hn, hd]
  by_cases ht' : Target C q
  · have hd := no_second_direct hc (hf.mono (by decide)) hw hu hq hp hne.symm ht'
    simp [branchPrice, ht, ht', hd]
  simp only [branchPrice, ht, ht', ite_false, OfNat.ofNat_ne_one]
  split_ifs <;> decide

lemma gate_supplied (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 3) (g : Fin C.size) : demand C E (.gate g) ≤ supplied C E (.gate g) := by
  have hd := (demand_bounds C E (.gate g)).2
  by_cases hout : Wire.gate g = C.outputs 0
  · rw [supplied, ite_eq_left hout]
    omega
  have hdeg : uses C (.gate g) = (univ.filter fun p => C.slotWire p = .gate g).card := by
    rw [uses, ite_eq_right hout, add_zero, C.outDeg_eq_card_filter]
  rw [supplied, ite_eq_right hout, add_zero]
  by_cases h1 : uses C (.gate g) = 1
  · obtain ⟨p, hp⟩ := card_eq_one.mp (hdeg.symm.trans h1)
    have hp' : C.slotWire p = .gate g :=
      (mem_filter.mp (show p ∈ univ.filter (fun q => C.slotWire q = .gate g) by simp [hp])).2
    rw [hp, sum_singleton, price_gate hp', gatePrice, ite_eq_left h1]
  have hlo : 2 ≤ uses C (.gate g) := by have := gate_used hn g; omega
  have hb : 2 * uses C (.gate g) ≤ (∑ p with C.slotWire p = .gate g, price C E p) := by
    have h := sum_le_sum (s := univ.filter (fun p => C.slotWire p = .gate g))
      (f := fun _ => 2) (g := price C E) (fun p hp => by
        rw [price_gate (mem_filter.mp hp).2]
        exact (gate_bounds _ _ _ _).1)
    rw [sum_const, smul_eq_mul, ← hdeg, mul_comm] at h
    exact h
  by_cases hu : uses C (.gate g) = 2
  · by_cases hw : Carries C E (.gate g)
    · obtain ⟨p, q, hne, hpq⟩ := card_eq_two.mp (hdeg.symm.trans hu)
      have hp : C.slotWire p = .gate g :=
        (mem_filter.mp (show p ∈ univ.filter (fun u => C.slotWire u = .gate g) by rw [hpq]; simp)).2
      have hq : C.slotWire q = .gate g :=
        (mem_filter.mp (show q ∈ univ.filter (fun u => C.slotWire u = .gate g) by rw [hpq]; simp)).2
      rw [hpq, sum_pair hne]
      exact hd.trans (branch_supplied hc hf hw hu hp hq hne)
    rw [demand, ite_eq_right hw]
    split_ifs <;> omega
  omega

theorem refined_noDeadGates (hn : C.NoDeadGates) (hc : C.Computes interpretation (single f))
    (hf : Resilient f E 3) (he : 1 < E.card) : 5 * E.card ≤ 3 * C.size + 3 := by
  have hinput : 10 * E.card ≤ ∑ i, supplied C E (.input i) := by
    calc
      _ = ∑ _ ∈ E, 10 := by simp [mul_comm]
      _ ≤ ∑ i ∈ E, supplied C E (.input i) := sum_le_sum fun _ hi => input_supplied hc hf he hi
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have hgate := sum_le_sum (s := univ) (fun g _ => price_bound hc hf g)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hgate
  have hsup := sum_le_sum (s := univ) (fun g _ => gate_supplied hn hc hf g)
  have hsum := sum_supplied C E
  omega

end Unbranched

/-- A shared circuit whose essential variables survive any three other
fixed inputs costs at least five thirds of their number, less one. -/
theorem Resilient.refined_size_bound (hf : Resilient f E 3) (he : 1 < E.card)
    (hc : C.Computes interpretation (single f)) : 5 * E.card ≤ 3 * C.size + 3 := by
  obtain ⟨C', hn, hs, h, _⟩ := C.exists_noDeadGates
  have hc' : C'.Computes interpretation (single f) :=
    fun x => (h interpretation x).trans (hc x)
  have := Unbranched.refined_noDeadGates hn hc' hf he
  omega

theorem Resilient.refined_complexity_bound (hf : Resilient f E 3) (he : 1 < E.card) :
    5 * E.card ≤ 3 * complexity interpretation (single f) + 3 := by
  obtain ⟨C, hc, hs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  rw [← hs]
  exact hf.refined_size_bound he hc

/-- Unrestricted sharing, depth and negation gates are allowed. -/
theorem hamiltonian_refined_complexity {m : ℕ} (hm : 8 ≤ m) :
    5 * (m * (m - 1)) ≤ 3 * complexity interpretation (single (directedHamiltonian m)) + 3 := by
  have he : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 8 * 7) (Nat.mul_le_mul hm (by omega))
  simpa only [card_arcInputs] using
    (hamiltonian_resilient (m := m) (k := 3) hm).refined_complexity_bound he

end QGCT.Quantum
