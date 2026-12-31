module

public import QGCT.Quantum.SatWeaveFormula
public import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization

/-!
# Simultaneous restriction of an arbitrary family

Uses the public spectral switching moment of CSLib Frontier’s TalAndreev module.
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

open Cslib.BitString Cslib.ForMathlib.Fin
open scoped BigOperators

variable {s : ℕ}

def Width (b m s : ℕ) := 1280 * (Nat.sqrt (2*s)+1) * (b+1) ≤ m

lemma Width.pos (h : Width b m s) : 1 ≤ m :=
  le_trans (by positivity : 0 < 1280 * (Nat.sqrt (2*s)+1)*(b+1)) h

lemma Width.moment (h : Width b m s) {f : BooleanFunction (b*m)}
    (hf : formulaSize f ≤ 2*s) :
    (𝔼 t : Fin b → Fin m, 𝔼 y : BitString (b*m),
      ((b+1:ℕ):ℝ) ^ totalDegree (fun x => bitVal ℝ (f ((prodGraph t).piecewise x y)))) ≤ 4 := by
  apply expect_blockRestrict_base_pow_totalDegree_le_formulaSize h.pos (by positivity)
  have hm : (0:ℝ) < m := by exact_mod_cast h.pos
  rw [div_le_div_iff₀ hm (by norm_num : (0:ℝ) < 2),one_mul]
  have ht : 1280*(Nat.sqrt (formulaSize f)+1)*(b+1) ≤ m :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.sqrt_le_sqrt hf) _))).trans h
  rw [show (640:ℝ) * ↑(Nat.sqrt (formulaSize f)+1) * ↑(b+1) * 2 =
    1280 * ↑(Nat.sqrt (formulaSize f)+1) * ↑(b+1) by ring]
  exact_mod_cast ht

def degree (f : BooleanFunction n) := totalDegree (fun x => bitVal ℝ (f x))

lemma signed_degree (f : BooleanFunction (b*m)) (t : Fin b → Fin m) (y : BitString (b*m)) :
    degree (f ∘ blockEmbed t y) ≤ degree (fun x => f ((prodGraph t).piecewise x y)) := by
  let g (x : BitString b) (i : Fin (b*m)) :=
    x (finProdFinEquiv.symm i).1 ^^ blockRestParity t y (finProdFinEquiv.symm i).1
  have hg (i) : (fun x => bitVal ℝ (g x i)) ∈ lowDegree ℝ (Fin b) 1 := by
    let j := (finProdFinEquiv.symm i).1
    change (fun x : BitString b => bitVal ℝ (x j ^^ blockRestParity t y j)) ∈ _
    cases blockRestParity t y j
    · simpa using bitVal_mem_lowDegree (R:=ℝ) j
    simp only [Bool.xor_true,bitVal_not]
    exact one_sub_mem_lowDegree (bitVal_mem_lowDegree j)
  exact totalDegree_le_iff_mem_lowDegree.mpr (comp_mem_lowDegree hg
    (mem_lowDegree_totalDegree (fun x => bitVal ℝ (f ((prodGraph t).piecewise x y)))))

/-- Tal's block moment gives a single parity-preserving restriction
that controls a whole family. Its members may share all their inputs. -/
theorem Width.simultaneous (h : Width b m s) (g : Fin k → BooleanFunction (b*m))
    (hg : ∀ i, formulaSize (g i) ≤ 2*s) :
    ∃ (t : Fin b → Fin m) (y : BitString (b*m)),
      ∑ i, (b+1)^degree (g i ∘ blockEmbed t y) ≤ 4*k := by
  let d (i : Fin k) (t : Fin b → Fin m) (y : BitString (b*m)) :=
    degree (fun x => g i ((prodGraph t).piecewise x y))
  have he : (𝔼 t, 𝔼 y, ∑ i, ((b+1:ℕ):ℝ)^d i t y) ≤ 4*k := by
    simp_rw [expect_sum_comm]
    exact (sum_le_sum (s:=univ) fun i _ => h.moment (hg i)).trans_eq (by simp [mul_comm])
  obtain ⟨t,_,ht⟩ := exists_le_of_expect_le ⟨fun _ => ⟨0,h.pos⟩,mem_univ _⟩ he
  obtain ⟨y,_,hy⟩ := exists_le_of_expect_le univ_nonempty ht
  have hu : (∑ i, (b+1)^d i t y) ≤ 4*k := by exact_mod_cast hy
  exact ⟨t,y,(sum_le_sum (fun i _ => Nat.pow_le_pow_right (by omega)
    (signed_degree (g i) t y))).trans hu⟩

end QGCT.Quantum.SatWeave
