module

public import QGCT.Quantum.DirectedTriples
import Mathlib.Tactic.Linarith

/-!
# A cost for each input lacking a three-gate certificate

Count multiply read inputs and early second signals in the same
circuit. The test size and the denominator in the density threshold
are independent parameters.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (directedHamiltonian)
open QGCT.Quantum.Components

namespace QGCT.Quantum.Triples

variable {m l p : ℕ} {C : Circuit signature (m*m) 1}

theorem signal_tradeoff_of_testable {t : ℕ} (hm : 4 ≤ m) (hl : 1 ≤ l)
    (ht : ∀ E ⊆ arcInputs m, Access.Testable (directedHamiltonian m) E (2*l+1) t)
    (hn : C.NoDeadGates)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    ∃ A ⊆ arcInputs m, (∀ i ∈ A, Ready C i) ∧
      6*l*(m*m) ≤ 2*l*C.size + 4*l*A.card + 2*(m*m) +
        4*l*(t + 2) + 6*l*m := by
  classical
  let X := arcInputs m
  let A := X.filter (Ready C)
  let E := X \ A
  have ha : A ⊆ X := filter_subset _ _
  have he : E ⊆ X := sdiff_subset
  have hsum : E.card + A.card = X.card := card_sdiff_add_card_eq_card ha
  have hx : X.card + m = m*m := by
    unfold X
    rw [card_arcInputs, ← show m*(m-1+1) = m*m by rw [Nat.sub_add_cancel (by omega)],
      Nat.mul_add, Nat.mul_one]
  have hf : Resilient (directedHamiltonian m) X 1 := hamiltonian_resilient (by omega)
  suffices h : 2*l*(X.card + 2*E.card) ≤ 2*l*(C.size + 2*(t+2)) + 2*X.card by
    refine ⟨A,ha,fun i hi => (mem_filter.mp hi).2,?_⟩
    linarith only [h,hx,congrArg (fun x => l*x) hsum,congrArg (fun x => l*x) hx]
  by_cases hs : 1 < E.card
  swap
  · have hx' : 1 < X.card := by
      have h := Nat.mul_le_mul (show 4 ≤ m from hm) (show 3 ≤ m-1 by omega)
      unfold X
      rw [card_arcInputs]
      omega
    have hbase := hf.size_bound hx' hc
    exact (Nat.mul_le_mul_left (2*l) (show X.card + 2*E.card ≤ C.size + 2*(t+2) by omega)).trans
      (Nat.le_add_right _ _)
  let U := X.filter (Sole C)
  let D := X \ U
  have hu : U ⊆ X := filter_subset _ _
  have hf' : Resilient (directedHamiltonian m) E 1 := fun i hi => hf i (he hi)
  have hn' : ∀ i ∈ E, ¬Ready C i :=
    fun i hi h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨he hi,h⟩)
  have heu : E ⊆ U := fun i hi => mem_filter.mpr
    ⟨he hi,sole_of_not_ready hn hc hf' hs (hn' i hi)⟩
  have hus := hs.trans_le (card_le_card heu)
  have hu' : Resilient (directedHamiltonian m) U 1 := fun i hi => hf i (hu hi)
  have hd : ∀ i ∈ D, 2 ≤ (readers C (.input i)).card := by
    intro i hi
    obtain ⟨hix,hiu⟩ := mem_sdiff.mp hi
    exact multiple_of_not_sole (fun h => hiu (mem_filter.mpr ⟨hix,h⟩))
  obtain ⟨F⟩ := readers_exist hc hu' hus (fun _ hi => (mem_filter.mp hi).2)
  obtain ⟨R⟩ := chains_of_not_ready hn hc hf' hs hn'
  obtain ⟨V⟩ := Levels.make F R heu sdiff_disjoint hd hn hc hu' hus t
  have h := Levels.size_bound hn hc hu' (ht E he) hs hl V
  have hdu : D.card + U.card = X.card := card_sdiff_add_card_eq_card hu
  rw [hdu] at h
  exact h.trans (by have := card_le_card he; omega)

theorem signal_tradeoff (hm : 4 ≤ m) (hl : 1 ≤ l) (hp : 1 ≤ p) (hn : C.NoDeadGates)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    ∃ A ⊆ arcInputs m, (∀ i ∈ A, Ready C i) ∧
      6*l*(m*m) ≤ 2*l*C.size + 4*l*A.card + 2*(m*m) +
        4*l*(Access.threshold m (8*(2*l+1)) p + 2) + 6*l*m :=
  signal_tradeoff_of_testable hm hl
    (fun _ he => Access.hamiltonian_testable (k := 2*l+1) (by omega) hp he) hn hc

end QGCT.Quantum.Triples
