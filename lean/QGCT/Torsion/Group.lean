module

public import QGCT.Torsion.Six
public import QGCT.Langlands.ArithmeticCharacter

/-!
# A pair of separately constant conjugacy classes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Torsion

open QGCT.Langlands.Arithmetic

abbrev GL₂ := GL (Fin 2) ℂ

def U : GL₂ := Units.ofPowEqOne _ 6 tick_return (by decide)
def R {t : ℝ} (h : |t| < 1) : GL₂ := Units.ofPowEqOne _ 2 (reflect_two h.le) (by decide)

theorem U_six : U ^ 6 = 1 := Units.pow_ofPowEqOne _ _
theorem R_two {t : ℝ} (h : |t| < 1) : R h ^ 2 = 1 := Units.pow_ofPowEqOne _ _

theorem R_six {t : ℝ} (h : |t| < 1) : R h ^ 6 = 1 := by
  rw [show 6 = 2 * 3 from rfl,pow_mul,R_two,one_pow]

theorem R_class {s t : ℝ} (hs : |s| < 1) (ht : |t| < 1) : IsConj (R hs) (R ht) := by
  rw [isConj_iff_traces (by decide : 2 ≠ (0:ℕ)) (R_two hs) (R_two ht)]
  intro j hj
  interval_cases j
  · simp
  rw [pow_one,pow_one]
  change (reflect s).trace = (reflect t).trace
  simp [reflect,Matrix.trace_fin_two_of]

def group (X Y : GL₂) := Subgroup.closure ({X,Y} : Set GL₂)

theorem moves {X Y : GL₂} (hf : Finite (group X Y)) (k : ℕ) :
    Returns (X.val ^ k * Y.val) := by
  let x : group X Y := ⟨X,Subgroup.subset_closure (by simp)⟩
  let y : group X Y := ⟨Y,Subgroup.subset_closure (by simp)⟩
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (x^k*y))
  have hh : (X^k * Y)^n = 1 := congrArg Subtype.val he
  refine ⟨n,hn,?_⟩
  rw [← Units.val_pow_eq_pow_val,← Units.val_mul,← Units.val_pow_eq_pow_val,hh]
  rfl

theorem finite_zero {t : ℝ} (h : |t| < 1) (hf : Finite (group U (R h))) : t = 0 := by
  have h₁ := moves hf 1
  rw [pow_one] at h₁
  exact short_words h h₁ (moves hf 3)

theorem primitive : IsPrimitiveRoot phase 6 := by
  rw [IsPrimitiveRoot.iff_orderOf]
  apply orderOf_eq_of_pow_and_pow_div_prime sixth
  intro p hp hd
  have : p = 2 ∨ p = 3 := by
    have h : p ∣ 2*3 := hd
    exact (hp.dvd_mul.mp h).imp
      ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp)
      ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp)
  rcases this with rfl|rfl
  · rw [show 6/2 = 3 by decide,cube]
    norm_num
  intro he
  change phase ^ 2 = 1 at he
  have hn := cube
  rw [pow_succ,he,one_mul] at hn
  have hh := unit_factor
  rw [hn] at hh
  norm_num at hh

end QGCT.Torsion
