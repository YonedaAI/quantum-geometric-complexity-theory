module

public import QGCT.Quantum.SatFlowLaw

/-!
# Shared-gate tradeoffs under arbitrary projections to parity
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

variable {R P : Finset (Pins C)} {v w : Pins C}

open Function

def turn (z : BitString n × Fin n) : BitString n × BitString n :=
  (z.1,update z.1 z.2 (!(z.1 z.2)))

lemma turn_inj : Function.Injective (turn (n:=n)) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  obtain ⟨rfl,h⟩ := Prod.mk.inj h
  by_cases e : i = j
  · rw [e]
  have hi := congrFun h i
  rw [update_self,update_of_ne e] at hi
  simp at hi

lemma parity_edges (n : ℕ) :
    2^n*n ≤ (boundary (parity n) univ).card := by
  have he : (univ : Finset (BitString n × Fin n)).card = 2^n*n := by
    rw [card_univ,Fintype.card_prod,SatTrace.words,Fintype.card_fin]
  rw [← he]
  refine card_le_card_of_injOn turn ?_ turn_inj.injOn
  rintro ⟨x,i⟩ _
  refine mem_boundary.mpr ⟨mem_univ _,mem_univ _,?_,?_⟩
  · exact hammingDist_update_of_ne (by simp [turn])
  change parity n x ≠ parity n (update x i (!(x i)))
  rw [parity_update_not]
  simp

lemma parity_sensitivity (n : ℕ) : n ≤ sensitivity (parity n) := by
  rw [sensitivity,le_div_iff₀ (by positivity : (0:ℝ) < 2^n),mul_comm]
  exact_mod_cast parity_edges n

theorem parity_info (hp : Projection e) (hc : response C e = parity n) :
    (n:ℝ)^2 ≤ reads C e * entropy (record C e (roots C)) := by
  have he := gate_entropy hp C
  rw [hc] at he
  exact (pow_le_pow_left₀ (by positivity) (parity_sensitivity n) 2).trans he

theorem parity_reuse (hp : Projection e) (hc : response C e = parity n) :
    n^2 ≤ reads C e * ((shared C).card+1) := by
  have he := gate_count hp C
  rw [hc] at he
  exact_mod_cast (pow_le_pow_left₀ (by positivity) (parity_sensitivity n) 2).trans he

/-- A live DAG must pay for both the number of shared gates and the
projected input occurrences, irrespective of internal fanout or depth. -/
theorem parity_live (hp : Projection e) (hc : response C e = parity n) (hl : C.NoDeadGates) :
    n^2 + (shared C).card*((shared C).card+1) ≤ (C.size+1)*((shared C).card+1) := by
  have hs := Nat.mul_le_mul_right ((shared C).card+1) (live_reads hl e)
  rw [Nat.add_mul] at hs
  exact (Nat.add_le_add_right (parity_reuse hp hc) _).trans hs

end QGCT.Quantum.SatFlow
