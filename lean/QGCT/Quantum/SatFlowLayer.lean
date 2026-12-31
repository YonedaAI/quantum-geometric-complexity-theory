module

public import QGCT.Quantum.SatFlowShell

/-!
# Information on adjacent central layers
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

variable {K : Type} {θ : BitString n → K}

def shellEntropy (θ : BitString n → K) :=
  info θ (shell n) / (shell n).card

lemma shell_nonneg (θ : BitString n → K) : 0 ≤ shellEntropy θ :=
  div_nonneg (info_nonneg _ _) (by positivity)

lemma shell_support [DecidableEq K] (h : ((shell n).image θ).card ≤ 2^k) :
    shellEntropy θ ≤ k := by
  rw [shellEntropy,div_le_iff₀ (by exact_mod_cast shell_pos n : 0 < ((shell n).card:ℝ))]
  apply info_support
  convert h using 1
  congr 2
  exact Subsingleton.elim _ _

def Alternates (θ : BitString n → K) :=
  ∀ x i, θ x ≠ θ (update x i (!(x i)))

lemma Alternates.record (hf : Alternates (response C e)) :
    Alternates (SatFlow.record C e (roots C)) := by
  intro x i h
  exact hf x i (congrFun h ⟨C.outputs 0,mem_insert_self _ _⟩)

/-- Unlike a bound on a full subcube, this bound only charges the
information visible where the Hamming weight takes two adjacent values. -/
theorem shell_lower (hp : Projection e) (hf : Alternates (response C e)) :
    (n:ℝ)^2 ≤ 4 * reads C e * shellEntropy (record C e (roots C)) := by
  let θ := record C e (roots C)
  let r := ∑ w ∈ roots C, cost C e (roots C) w
  have ht : ((shell n).card:ℝ) * n ≤ 2*(boundary θ (shell n)).card := by
    exact_mod_cast shell_edges hf.record
  have h : ((boundary θ (shell n)).card:ℝ)^2 ≤ r * (shell n).card * info θ (shell n) :=
    (full_law hp (roots C) _).1
  have hr : (r:ℝ) ≤ reads C e := Nat.cast_le.mpr (roots_cost _ _)
  have hm : (0:ℝ) < (shell n).card := by exact_mod_cast shell_pos n
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 4)) (shell_nonneg _))
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  calc
    _ = (((shell n).card:ℝ)*n)^2 := (mul_pow _ _ _).symm
    _ ≤ (2*((boundary θ (shell n)).card:ℝ))^2 := pow_le_pow_left₀ (by positivity) ht _
    _ = 4*((boundary θ (shell n)).card:ℝ)^2 := by ring
    _ ≤ 4*(r * (shell n).card * info θ (shell n)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by unfold shellEntropy θ;field_simp

end QGCT.Quantum.SatFlow
