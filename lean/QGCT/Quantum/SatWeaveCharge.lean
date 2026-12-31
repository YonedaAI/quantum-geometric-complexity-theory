module

public import QGCT.Quantum.SatWeaveNetwork

/-!
# Charging clipped costs to the original circuit’s extra occurrences
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

variable {Ω : Type} {μ : Gauge Ω} {s : ℕ} {f : Signal Ω}

open QGCT.Quantum.Unbranched

def extra (C : Circuit signature L 1) (g : Fin C.size) := uses C (.gate g) - 1

def reuse (C : Circuit signature L 1) (p : Fin C.size → ℕ) := ∑ g, extra C g * p g

lemma all_slots (C : Circuit signature L 1) :
    (∑ i, uses C (.input i)) + (∑ g, uses C (.gate g)) ≤ 2*C.size+1 := by
  have he := sum_uses C (fun _ => 1)
  simp only [Nat.mul_one,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  change (∑ i, uses C (.input i)) + (∑ g, uses C (.gate g)) =
    (∑ g, signature.Arity (C.program.lines g).op) + 1 at he
  have hs := C.sum_outDeg_le_of_fanInAtMost C.fanInAtMost_two
  rw [C.sum_outDeg] at hs
  omega

lemma extra_total (C : Circuit signature L 1) :
    (∑ g, extra C g) ≤ 2*C.size+1 :=
  (sum_le_sum (fun g _ => Nat.sub_le (uses C (.gate g)) 1)).trans
    ((Nat.le_add_left _ _).trans (all_slots C))

namespace Network

variable (T : Network Ω L)

lemma input_charge :
    (∑ i, uses T.C (.input i) * T.fee (.input i)) ≤ 5*(2*T.C.size+1) := by
  have hu := (Nat.le_add_right _ _).trans (all_slots T.C)
  refine le_trans ?_ (Nat.mul_le_mul_left 5 hu)
  rw [mul_sum]
  exact sum_le_sum fun i _ => (Nat.mul_le_mul_left _ (T.fee_input i)).trans_eq (Nat.mul_comm _ _)

lemma gate_charge :
    (∑ g, uses T.C (.gate g) * T.fee (.gate g)) ≤
      (∑ g, T.fee (.gate g)) + 18*reuse T.C T.clip := by
  rw [reuse,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  have he : uses T.C (.gate g) ≤ 1 + extra T.C g := by unfold extra;omega
  calc
    _ ≤ (1+extra T.C g)*T.fee (.gate g) := Nat.mul_le_mul_right _ he
    _ = T.fee (.gate g) + extra T.C g * T.fee (.gate g) := by ring
    _ ≤ T.fee (.gate g) + extra T.C g * (18*T.clip g) :=
      Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (T.fee_gate g))
    _ = _ := by ring

lemma released_charge :
    T.s * (∑ g, (T.released g).card) ≤ 5*(2*T.C.size+1) + 18*reuse T.C T.clip := by
  have hb := sum_le_sum (s:=univ) (fun g _ => T.balance g)
  rw [sum_add_distrib,← mul_sum] at hb
  have he := (sum_uses T.C T.fee).symm.trans_le
    (Nat.add_le_add T.input_charge T.gate_charge)
  have ht := hb.trans ((Nat.le_add_right _ _).trans he)
  omega

/-- The output is determined by a collection of low-cost signals. The
charge for each extra use saturates at a fixed scale, even if the
signal itself requires an arbitrarily expensive formula. -/
theorem collection :
    ∃ A : Finset (Signal Ω), (∀ g ∈ A, T.μ.price g ≤ 2*T.s) ∧
      Knows A (T.probe (T.C.outputs 0)) ∧
      T.s * A.card ≤ 5*(2*T.C.size+1) + 18*reuse T.C T.clip + 2*T.s := by
  refine ⟨T.atoms,T.atoms_small,T.knows_output,?_⟩
  have hu := Nat.mul_le_mul_left T.s T.atoms_card
  rw [Nat.mul_add,Nat.mul_comm T.s 2] at hu
  exact hu.trans (Nat.add_le_add T.released_charge le_rfl)

end Network

end QGCT.Quantum.SatWeave
