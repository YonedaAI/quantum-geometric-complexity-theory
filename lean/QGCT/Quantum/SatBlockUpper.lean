module

public import QGCT.Quantum.SatBlockFamilies

/-!
# Actual circuit cost bounds for all integer gate budgets
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBlock

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L k m d g p b s : ℕ} {e : BitString n → BitString L}
    {f h : BooleanFunction n} {η : ℕ → ℕ}
    {S T : Set (BooleanFunction n)} {A B : Finset (Fin n)} {R : List (BooleanFunction n)}
    {P : Program signature L m} {w : Wire L m}

variable {r c N H : ℕ} {a : Fin n → Fin L}

theorem total (ha : ∀ x, e x ∘ a = x) (hr : 0 < r) (hn : r ≤ n) :
    ∃ C : Circuit signature L 1, response C e = parity n ∧ C.size ≤ 24*r*n ∧
      r * SatBand.totalCost C e ∅ ^ 2 ≤ 512*n^3 := by
  obtain ⟨b,hb,hh,hz⟩ := approximate hr
  obtain ⟨C,hC,hg,hp⟩ := total_dyadic ha hb (hh.trans hn)
  refine ⟨C,hC,hg.trans ?_,?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
  linarith only [hp,Nat.mul_le_mul_right (SatBand.totalCost C e ∅ ^ 2) hz]

theorem cost (ha : ∀ x, e x ∘ a = x) (hr : 0 < r) (hn : r ≤ n) (hN : r ≤ N) :
    ∃ C : Circuit signature L 1, response C e = parity n ∧ C.size ≤ 24*r*n ∧
      r * SatBand.clippedCost C e N ∅ ^ 3 ≤ 8192*n^3*N := by
  obtain ⟨b,hb,hh,hz⟩ := approximate hr
  obtain ⟨C,hC,hg,hp⟩ := cost_dyadic ha hb (hh.trans hn) (hh.trans hN)
  refine ⟨C,hC,hg.trans ?_,?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
  linarith only [hp,Nat.mul_le_mul_right (SatBand.clippedCost C e N ∅ ^ 3) hz]

/-- The witness for an upper bound is allowed to depend on N.
The lower bound must hold for every circuit under the same ceiling. -/
def Within (C : Circuit signature L 1) (e : BitString n → BitString L) (r : ℕ) :=
  response C e = parity n ∧ C.size ≤ 24*r*n

lemma Within.slots {C : Circuit signature L 1} (h : Within C e r)
    (hr : 0 < r) (hn : r ≤ n) : 2*C.size+1 ≤ 49*r*n := by
  have ht := Nat.mul_pos hr (hr.trans_le hn)
  linarith only [h.2,ht]


end QGCT.Quantum.SatBlock
