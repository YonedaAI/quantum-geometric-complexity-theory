module

public import QGCT.Quantum.SatCorrelationPacking

/-!
# How many alternate inputs can shared gates fail to separate?
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {J : Type*} [Fintype J] {v : J → BitString n} {r : J → ℝ}
/-- Uniform average of the total weight of retained odd shifts. -/
def retained (θ : BitString n → I) (v : J → BitString n) (r : J → ℝ) :=
  (∑ x, ∑ j, if θ x = θ (x+v j) then r j else 0) / (2:ℝ)^n

lemma retained_eq (θ : BitString n → I) (v : J → BitString n) (r : J → ℝ) :
    retained θ v r = quotient (translated θ v r) (fun _ => 1) := by
  have he (x) := translated_sum θ v r x (fun _ => 1)
  simp only [mul_one] at he
  simp [retained,quotient,mass,scaleBy,energy,he]

lemma retained_full (hs : ∀ j, Period θ (v j)) :
    retained θ v r = ∑ j, r j := by
  have hk (x) (j) := (hs j x).symm
  simp only [retained,ite_eq_left (hk _ _),sum_const,card_univ,SatTrace.words,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  field_simp

/-- Every hitting set for the odd periods must meet the fractional
packing. This gives the direct parity coefficient even when the record
changes on every individual bit flip. -/
theorem OddPacking.hit (hr : OddPacking v r) (hs : ∀ j, Period θ (v j))
    {S : Finset (Fin n)} (ht : Hits θ S) :
    (∑ j, r j) ≤ S.card := by
  calc
    _ ≤ ∑ j, ∑ i ∈ S, if v j i then r j else 0 := by
      refine sum_le_sum fun j _ => ?_
      obtain ⟨i,hi,hv⟩ := ht _ (hs j) (hr.odd j)
      have hm := single_le_sum (s:=S) (f:=fun i => if v j i then r j else 0)
        (fun _ _ => by split;exact hr.nonneg _;exact le_rfl) hi
      simpa [hv] using hm
    _ ≤ _ := by
      rw [sum_comm]
      simpa using sum_le_sum (s:=S) (fun i _ => hr.prices i)

theorem OddPacking.direct (hr : OddPacking v r) (hs : ∀ j, Period θ (v j))
    (hp : Projection e) {g : BooleanFunction L} (he : ∀ x, g (e x) = parity n x)
    {Z : Type*} [Fintype Z] {B : I → BitAlgorithm L Z} (h : Decides e θ B T g (1/3)) :
    (∑ j, r j) ≤ 2 * T := by
  obtain ⟨S,hS,ht⟩ := controlled_hits hp he h
  exact (hr.hit hs ht).trans (by exact_mod_cast hS)

theorem OddPacking.output (hr : OddPacking v r) (hp : Projection e)
    (hc : response C e = parity n) :
    paid C e (signals C) + retained (record C e (signals C)) v r ^ 2 ≤ (reads C e : ℝ) := by
  rw [retained_eq]
  exact unshared_output hp (hc.symm ▸ hr.residual _) _

theorem OddPacking.quantum (hr : OddPacking v r) (hp : Projection e) (hs : signals C ⊆ R)
    {A Z : Type*} [Fintype A] [Fintype Z] {D : Process (BitString n) A Z}
    (ha : Access D C e R T) (hg : D.Decides T (parity n)) :
    retained (record C e R) v r ^ 2 ≤ 36 ^ 2 * T ^ 2 * (max 1 (reads C e) : ℕ) := by
  rw [retained_eq]
  exact wires hp hs ha hg (hr.residual _) _

end QGCT.Quantum.SatCorrelation
