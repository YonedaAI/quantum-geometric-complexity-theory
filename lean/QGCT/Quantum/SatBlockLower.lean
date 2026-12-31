module

public import QGCT.Quantum.SatBlockUpper

/-!
# Matching lower inequalities under the same size ceiling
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

variable {C : Circuit signature L 1} {E : Finset (Pins C)}

theorem Within.total (h : Within C e r) (hp : Projection e)
    (hr : 0 < r) (hn : r ≤ n) (he : 196*r*(E.card+1) ≤ n) :
    n^3 ≤ 784*r*(E.card+1) * SatBand.totalCost C e E ^ 2 := by
  have hv : (n:ℝ) ≤ drift (response C e) := by rw [h.1]; exact parity_sensitivity _
  have hh := h.slots hr hn
  have ht : 4*(2*C.size+1)*(E.card+1) ≤ n^2 := by
    linarith only [Nat.mul_le_mul_right (E.card+1) hh,Nat.mul_le_mul_right n he]
  have hu := SatBand.fourth_nat hp hv ht
  apply Nat.le_of_mul_le_mul_left _ (hr.trans_le hn)
  linarith only [hu,Nat.mul_le_mul_right ((E.card+1)*SatBand.totalCost C e E ^ 2) hh]

theorem Within.clipped (h : Within C e r) (hp : Projection e)
    (hr : 0 < r) (hn : r ≤ n) (hN : 49*r ≤ N) (E : Finset (Pins C)) :
    27*n^3*N ≤ 3136*r * ((E.card+1)*N + SatBand.clippedCost C e N E)^3 := by
  have hv : (n:ℝ) ≤ drift (response C e) := by rw [h.1]; exact parity_sensitivity _
  have hh := h.slots hr hn
  have ht : 2*C.size+1 ≤ n*N := by linarith only [hh,Nat.mul_le_mul_right n hN]
  have hu := SatBand.cubic_nat hp hv ht E
  apply Nat.le_of_mul_le_mul_left _ (hr.trans_le hn)
  linarith only [hu,Nat.mul_le_mul_right (((E.card+1)*N + SatBand.clippedCost C e N E)^3) hh]

theorem Within.cost (h : Within C e r) (hp : Projection e)
    (hr : 0 < r) (hn : r ≤ n) (hN : 49*r ≤ N)
    (he : 1024*r*(E.card+1)^3*N^2 ≤ n^3) :
    n^3*N ≤ 1024*r * SatBand.clippedCost C e N E ^ 3 := by
  let x := (E.card+1)*N
  let y := SatBand.clippedCost C e N E
  have hu := h.clipped hp hr hn hN E
  have hx : x ≤ y := by
    by_contra! hz
    have hh := Nat.mul_le_mul_left (3136*r) (Nat.pow_le_pow_left
      (show x+y ≤ 2*x by omega) 3)
    have ht : 0 < n^3*N := Nat.mul_pos (pow_pos (hr.trans_le hn) _) (by omega)
    unfold x y at hh
    linarith only [hu,hh,Nat.mul_le_mul_right N he,ht]
  have hh := Nat.mul_le_mul_left (3136*r) (Nat.pow_le_pow_left (show x+y ≤ 2*y by omega) 3)
  unfold x y at hh
  linarith only [hu,hh,Nat.zero_le (r * SatBand.clippedCost C e N E ^ 3)]


end QGCT.Quantum.SatBlock
