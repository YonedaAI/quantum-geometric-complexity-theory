module

public import QGCT.NameGrowth.Base
public import QGCT.Quantum.SatDensityTop
import CslibFrontier.Computability.Circuit.InnerSize

/-!
# Comparing the budget count with exact unit encodings and mistake sets
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.SatEntropy QGCT.Quantum.SatRobust
open scoped Classical

namespace QGCT.NameGrowth

variable {L : ℕ} {σ : Signature}

lemma family_units (L : ℕ) : family 11 L = budgetSets L := by
  ext S
  rw [mem_family,mem_budgetSets]
  rfl

lemma unit_upper (L : ℕ) : (unitKeys L).card ≤ number 11 L := by
  rw [number,family_units]
  exact card_le_card (units_budget L)

lemma density_factor (hl : 431 ≤ L) :
    2^118 * (L+19)^3 * (L+1)^4 ≤ (L+19)^27 := by
  have h : 2^118 ≤ (L+19)^20 := by
    calc
      _ ≤ 2^(6*20) := Nat.pow_le_pow_right (by decide) (by decide)
      _ = (2^6)^20 := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ (L+19)^20 * (L+19)^3 * (L+19)^4 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ h) (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [← pow_add,← pow_add]

lemma width_le_keys (C : Circuit σ L 1) (B : Interpretation σ Bool) :
    errorWidth C B ≤ ((wrong C B).image keys).card := by
  have he : (wrong C B).image (@QGCT.Quantum.SatRobust.support L) =
      ((wrong C B).image keys).image (fun S : Finset ℕ => (S : Set ℕ)) := by
    rw [image_image]
    exact image_congr fun x _ => support_eq x
  exact (errorWidth_le C B).trans (by rw [he];exact card_image_le)

theorem error_bracket {L : ℕ} {σ : Signature} (C : Circuit σ L 1) (B : Interpretation σ Bool)
    (hf : C.FanInAtMost 2) (hl : 431 ≤ L) (hs : C.size+426 ≤ L) :
    number 11 L ≤ (L+19)^27 * errorWidth C B ∧
    errorWidth C B ≤ ((wrong C B).image keys).card ∧
    ((wrong C B).image keys).card ≤ number 11 L := by
  refine ⟨?_,width_le_keys C B,(card_le_card (mistakes_units C B)).trans (unit_upper L)⟩
  obtain ⟨P,Q,hp,hq,he,hi⟩ := missing_sign (n:=201) hf hs
  rw [number,family_units]
  exact (unread_density hl hp hq he hi B).trans
    (Nat.mul_le_mul_right _ (density_factor hl))

/-- A one-gate constant-false circuit makes mistakes exactly on
satisfiable valid inputs. Thus its error width is the satisfiable
antichain width, without a hardness hypothesis. -/
theorem yes_bracket (L : ℕ) (hl : 431 ≤ L) :
    number 11 L ≤ (L+19)^27 * maximum L ∧ maximum L ≤ yesCount L ∧
      yesCount L ≤ number 11 L := by
  obtain ⟨C,hC,hs⟩ := (Synthesis.full_const (k:=2) (s:=inputs L) false).exists_circuit
  have hw : wrong C fullInterpretation = yes L := by
    ext x
    simp [wrong,yes,hC x,single]
  have h := error_bracket C fullInterpretation C.fanInAtMost_fullSignature hl (by omega)
  rw [errorWidth,hw] at h
  exact h

lemma yes_units (L : ℕ) : yesCount L ≤ (unitKeys L).card := by
  apply card_le_card
  apply image_mono
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩

theorem unit_bracket (L : ℕ) (hl : 431 ≤ L) :
    number 11 L ≤ (L+19)^27 * (unitKeys L).card ∧ (unitKeys L).card ≤ number 11 L := by
  refine ⟨(yes_bracket L hl).1.trans ?_,unit_upper L⟩
  exact Nat.mul_le_mul_left _ ((maximum_le L).trans (yes_units L))

end QGCT.NameGrowth
