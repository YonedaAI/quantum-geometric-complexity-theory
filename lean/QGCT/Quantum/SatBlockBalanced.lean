module

public import QGCT.Quantum.SatBlockRecipe

/-!
# Balanced parity formulas for the charged shared values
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

def Fits (A : Finset (Fin n)) (b : ℕ) := 0 < A.card ∧ A.card ≤ b

lemma Fits.single (h : Fits A 1) : ∃ i, A = {i} :=
  card_eq_one.mp (Nat.le_antisymm h.2 h.1)

lemma Fits.halves (h : Fits A (2*b)) (ha : ¬ Fits A b) :
    ∃ U V, Disjoint U V ∧ U ∪ V = A ∧ Fits U b ∧ Fits V b := by
  unfold Fits at h ha
  obtain ⟨U,hU,hu⟩ := exists_subset_card_eq (show b ≤ A.card by omega)
  refine ⟨U,A \ U,disjoint_sdiff_self_right,union_sdiff_of_subset hU,?_,?_⟩
  · unfold Fits
    omega
  unfold Fits
  rw [card_sdiff_of_subset hU]
  omega

lemma formula (hA : Fits A (2^k)) :
    ∃ F : Formula signature n, F.leafSize ≤ (2^k)^2 ∧
      ∀ x, F.eval interpretation x = parityOn A x := by
  induction k generalizing A with
  | zero =>
    obtain ⟨i,rfl⟩ := hA.single
    exact ⟨.input i,by simp,fun x => by simp⟩
  | succ k ih =>
    rw [pow_succ' 2 k] at hA ⊢
    by_cases h : Fits A (2^k)
    · obtain ⟨F,hF,he⟩ := ih h
      exact ⟨F,hF.trans (by nlinarith),he⟩
    obtain ⟨U,V,hd,rfl,hu,hv⟩ := hA.halves h
    obtain ⟨F,hF,he⟩ := ih hu
    obtain ⟨G,hG,hg⟩ := ih hv
    refine ⟨F.xor G,?_,fun x => by rw [Formula.eval_xor,he,hg,parityOn_union hd]⟩
    rw [Formula.leafSize_xor]
    linarith only [hF,hG]

lemma minimum_le (hA : Fits A (2^k)) : minimum (parityOn A) ≤ (2^k)^2 :=
  Nat.sInf_le (s:={m : ℕ | ∃ F : Formula signature n, F.leafSize ≤ m ∧
    ∀ x, F.eval interpretation x = parityOn A x}) (formula hA)


end QGCT.Quantum.SatBlock
