module

public import QGCT.Return.Degree

/-!
# Classification of the entire Euler denominator at one closed point
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Cslib Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
variable {I X α : Type*} [Fintype I] [DecidableEq I]
variable {A : Matrix I I ℂ} {n : ℕ}

open Langlands.Arithmetic PowerSeries
variable {L d : ℕ} {U V : GL I ℂ}

theorem factor_conj (hd : d ≠ 0) (hL : L ≠ 0) (hU : U^L = 1) (hV : V^L = 1) :
    inverseFactor U.val d = inverseFactor V.val d ↔ IsConj U V := by
  constructor
  · intro h
    rw [inverseFactor_expand _ hd,inverseFactor_expand _ hd] at h
    have hh : affineDenominator 1 U.val = affineDenominator 1 V.val := by
      ext j
      exact (coeff_expand_mul d hd (affineDenominator 1 U.val) j).symm.trans
        ((congrArg (coeff (R:=ℂ) (d*j)) h).trans (coeff_expand_mul d hd _ j))
    rw [← affineL_eq_iff_isConj (by decide : 1 ≠ 0) hL hU hV,affineL,affineL,hh]
  rintro h
  obtain ⟨T,hT⟩ := isConj_iff.mp h
  rw [←hT,inverseFactor_conjugate]

variable [NeZero L] {u v : I → Fin L} {k : Type*} [Field k]

def denominator (U : GL I ℂ) (P : Place k) :=
  inverseFactor (U^degree P).val (degree P)

def Blind (L : ℕ) (P : Place k) := Even (degree P / Nat.gcd L (degree P))

theorem place_iff (hu : Graded u U.val) (hv : Graded v V.val)
    (hU : U^(L+L) = 1) (hV : V^(L+L) = 1) (P : Place k) :
    denominator U P = denominator V P ↔
      Blind L P ∨ (U.val-1).rank = (V.val-1).rank := by
  rw [denominator,denominator,factor_conj (degree_pos P).ne'
    (Nat.add_pos_left (NeZero.pos L) L).ne' (order_power _ hU) (order_power _ hV)]
  exact powered hu hv hU hV _

theorem detects_odd (L : ℕ) {P : Place k} (h : Odd (degree P)) :
    ¬ Blind L P := by
  intro h'
  apply Nat.not_even_iff_odd.mpr h
  have hmul := Even.mul_left (show Even (degree P / Nat.gcd L (degree P)) from h') (Nat.gcd L (degree P))
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] at hmul
end QGCT.Return
