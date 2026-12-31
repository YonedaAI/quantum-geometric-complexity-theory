module

public import QGCT.Quantum.SatWeaveCharge

/-!
# Capped semantic prices on arbitrary shared circuits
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

variable {s : ℕ} {C : Circuit signature L 1}
    {e : Domain b m → BitString L} {H : Finset (BooleanFunction b)}

def complexity (C : Circuit signature L 1) (e : Domain b m → BitString L)
    (h : BooleanFunction b) (g : Fin C.size) :=
  formulaSize (observe C e (.gate g) ∘ fix h)

def tariff (C : Circuit signature L 1) (e : Domain b m → BitString L)
    (H : Finset (BooleanFunction b)) (s : ℕ) (g : Fin C.size) :=
  min s (H.sup fun h => complexity C e h g)

/-- The dictionary may be any subfamily of truth tables. The price is
the largest *minimum* formula size of that actual signal after fixing
one table, capped at s. Only its extra uses are charged. -/
theorem restricted_charge (w : Width b m s) (hs : 1 ≤ s)
    (hp : Projection e) (he : response C e = andreev b m)
    (hk : 2^k ≤ H.card) :
    s*k ≤ 60*(2*C.size+1) + 216*reuse C (tariff C e H s) + 24*s := by
  let T : Network (Domain b m) L := ⟨C,e,measure m H,s,hs,measured_input H e hp⟩
  obtain ⟨A,hA,hf,ht⟩ := T.collection
  change Knows A (response C e) at hf
  rw [he] at hf
  have hi := signals_needed w hA hf hk
  change s*A.card ≤ 5*(2*C.size+1) + 18*reuse C (tariff C e H s) + 2*s at ht
  exact (Nat.mul_le_mul_left s hi).trans (by rw [Nat.mul_left_comm s 12];omega)

lemma function_card (b : ℕ) : Fintype.card (BooleanFunction b) = 2^(2^b) := by
  change Fintype.card ((Fin b → Bool) → Bool) = _
  simp

theorem full_charge (w : Width b m s) (hs : 1 ≤ s)
    (hp : Projection e) (he : response C e = andreev b m) :
    s*2^b ≤ 60*(2*C.size+1) + 216*reuse C (tariff C e univ s) + 24*s :=
  restricted_charge w hs hp he (by rw [card_univ,function_card])

def duplication (C : Circuit signature L 1) := ∑ g, extra C g

lemma tariff_total (C : Circuit signature L 1) (e : Domain b m → BitString L)
    (H : Finset (BooleanFunction b)) (s : ℕ) :
    reuse C (tariff C e H s) ≤ s * duplication C := by
  rw [reuse,duplication,mul_sum]
  exact sum_le_sum fun g _ =>
    (Nat.mul_le_mul_left _ (min_le_left _ _)).trans_eq (Nat.mul_comm _ _)

theorem fanout_charge (w : Width b m s) (hs : 1 ≤ s)
    (hp : Projection e) (he : response C e = andreev b m) :
    s*2^b ≤ 60*(2*C.size+1) + s*(216*duplication C + 24) := by
  have hi := full_charge w hs hp he
  have ht := tariff_total C e univ s
  rw [Nat.mul_add s,Nat.mul_left_comm s 216,Nat.mul_comm s 24]
  omega

end QGCT.Quantum.SatWeave
