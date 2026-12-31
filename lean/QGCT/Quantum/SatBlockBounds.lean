module

public import QGCT.Quantum.SatBlockPower

/-!
# Upper bounds for a prescribed ratio of gates to bits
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

lemma clipped_mono (C : Circuit signature L 1) (e : BitString n → BitString L)
    (h : N ≤ k) :
    SatBand.clippedCost C e N ∅ ≤ SatBand.clippedCost C e k ∅ :=
  sum_le_sum fun _ _ => min_le_min h le_rfl

lemma clipped_le (C : Circuit signature L 1) (e : BitString n → BitString L)
    (N : ℕ) :
    SatBand.clippedCost C e N ∅ ≤ SatBand.totalCost C e ∅ :=
  sum_le_sum fun _ _ => min_le_right _ _

lemma direct_bound (ha : ∀ x, e x ∘ a = x) (hn : 0 < n)
    (hr : Dyadic r) (hb : Dyadic b) (hs : n ≤ r*b^2) (hu : r*b^2 ≤ 4*n) :
    ∃ C : Circuit signature L 1, response C e = parity n ∧ C.size ≤ 24*r*n ∧
      SatBand.totalCost C e ∅ ≤ 8*n*b := by
  obtain ⟨C,hC,hg,hp⟩ := direct ha hb (hr.mul hb) hn (by linarith only [hs])
  refine ⟨C,hC,hg.trans ?_,hp.trans ?_⟩
  · linarith only [hu,Nat.mul_le_mul_left r hu,Nat.le_mul_of_pos_left n hr.pos]
  linarith only [Nat.mul_le_mul_right b hu]

lemma grouped_bound (ha : ∀ x, e x ∘ a = x) (hn : 0 < n)
    (hr : Dyadic r) (hb : Dyadic b) (hs : r*b^2 ≤ n) (hN : N ≤ r*b^3) :
    ∃ C : Circuit signature L 1, response C e = parity n ∧ C.size ≤ 24*r*n ∧
      SatBand.clippedCost C e N ∅ ≤ 8*n*b := by
  have hx := Nat.mul_pos hr.pos (pow_pos hb.pos 2)
  obtain ⟨H,hH,hh,hu,_⟩ := cover hx hs (le_refl 1)
  rw [pow_one] at hh
  rw [pow_one,pow_one] at hu
  obtain ⟨C,hC,hg,hp⟩ := clipped ha hb (hr.mul hb) hH hn (by linarith only [hh])
  refine ⟨C,hC,hg.trans ?_,(clipped_mono C e (show N ≤ r*b*b^2 by linarith only [hN])).trans
    (hp.trans ?_)⟩
  · have hy := Nat.le_mul_of_pos_left H hx
    linarith only [hu,hy,Nat.mul_le_mul_left r hu,Nat.le_mul_of_pos_left n hr.pos,
      Nat.zero_le (r*n)]
  linarith only [Nat.mul_le_mul_right b hu]


end QGCT.Quantum.SatBlock
