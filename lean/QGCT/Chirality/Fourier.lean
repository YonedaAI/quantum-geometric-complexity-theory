module

public import QGCT.Chirality.Readings

/-!
# Interpolation with the nested clocks
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor QGCT.Resolution

namespace QGCT.Chirality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

variable {K d : ℕ}

def evaluate (c : Fin K → ℂ) (t : Circle) := ∑ m, c m * (t:ℂ)^m.val

def pulse (d : ℕ) (j : Fin (d+1)) (m : Fin (period d)) :=
  weight (clock j.val) m.val

def combine (a : Fin (d+1) → ℂ) (m : Fin (period d)) :=
  ∑ j, a j * pulse d j m

theorem diagonal (i j : Fin (d+1)) :
    evaluate (pulse d i) (clock j.val) = if i = j then (period d:ℂ) else 0 := by
  let q := (clock i.val:ℂ)⁻¹ * clock j.val
  have he : evaluate (pulse d i) (clock j.val) = ∑ n ∈ range (period d), q^n := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [evaluate,pulse,weight,q,mul_pow]
  rw [he]
  split
  next hij =>
    have hh : q = 1 := by unfold q; rw [hij,inv_mul_cancel₀ (Circle.coe_ne_zero _)]
    simp [hh]
  next hij =>
    have hn : q ≠ 1 := by
      intro hh
      have ht := congrArg ((clock i.val:ℂ) * ·) hh
      unfold q at ht
      rw [mul_inv_cancel_left₀ (Circle.coe_ne_zero _),mul_one] at ht
      exact hij (Fin.ext (clock_inj (Circle.coe_inj.mp ht.symm)))
    have hq : q ^ period d = 1 := by
      unfold q
      rw [mul_pow,inv_pow,together (Nat.le_of_lt_succ i.isLt),
        together (Nat.le_of_lt_succ j.isLt),inv_one,mul_one]
    rw [geom_sum_eq hn,hq,sub_self,zero_div]

theorem interpolate (a : Fin (d+1) → ℂ) (j : Fin (d+1)) :
    evaluate (combine a) (clock j.val) = a j * period d := by
  simp only [evaluate,combine,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  change (∑ i, a i * evaluate (pulse d i) (clock j.val)) = _
  simp [diagonal]

theorem packet_sum (A : Experiment E) (x : E) (a : Fin (d+1) → ℂ) :
    (∑ j, a j • packet A x (pulse d j)) = packet A x (combine a) := by
  simp only [packet,combine,smul_sum,sum_smul,smul_smul]
  rw [sum_comm]

end QGCT.Chirality
