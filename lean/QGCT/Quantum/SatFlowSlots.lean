module

public import QGCT.Quantum.SatFlowAccounting

/-!
# Direct gate and slot counts with and without unused gates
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

lemma slots (C : Circuit signature L 1) (e : BitString n → BitString L) :
    reads C e + ∑ g, uses C (.gate g) ≤ 2*C.size+1 := by
  have he := sum_uses C (fun _ => 1)
  simp only [Nat.mul_one,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  change (∑ i, uses C (.input i)) + (∑ g, uses C (.gate g)) =
    (∑ g, signature.Arity (C.program.lines g).op) + 1 at he
  have hs := C.sum_outDeg_le_of_fanInAtMost C.fanInAtMost_two
  rw [C.sum_outDeg] at hs
  have hu : reads C e ≤ ∑ i, uses C (.input i) := by
    apply sum_le_sum
    intro i _
    unfold inputCost
    split <;> simp
  omega

theorem shared_reads (C : Circuit signature L 1) (e : BitString n → BitString L) :
    reads C e + 2*(shared C).card ≤ 2*C.size+1 := by
  have ht : 2*(shared C).card ≤ ∑ g, uses C (.gate g) := by
    rw [Nat.mul_comm,← smul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ (shared C)))
    exact sum_le_sum fun g hg => (mem_shared _).mp hg
  exact (Nat.add_le_add_left ht _).trans (slots C e)

lemma reads_bound (C : Circuit signature L 1) (e : BitString n → BitString L) :
    reads C e ≤ 2*C.size+1 :=
  (Nat.le_add_right _ _).trans (slots C e)

theorem live_reads (h : C.NoDeadGates) (e : BitString n → BitString L) :
    reads C e + (shared C).card ≤ C.size+1 := by
  have hu (g : Fin C.size) :
      1 + (if 2 ≤ uses C (.gate g) then 1 else 0) ≤ uses C (.gate g) := by
    have := gate_used h g
    split <;> omega
  have hs := sum_le_sum (s:=univ) fun g _ => hu g
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one,← card_filter] at hs
  change C.size + (shared C).card ≤ _ at hs
  have := slots C e
  omega

end QGCT.Quantum.SatFlow
