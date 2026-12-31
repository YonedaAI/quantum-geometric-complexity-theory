module

public import QGCT.Marked.Clock
public import QGCT.TensorPricing.Bond

/-!
# Representing a marked state by an involution

A mixed trace of two operators reads a vector coefficient. A single
conjugation of both operators preserves the measurement.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


open QGCT.TensorPricing

variable {W : Type*} {v : W → ℂ}

def pin (v : W → ℂ) := vecMulVec v (star v)

theorem pin_self (v : W → ℂ) : (pin v)ᴴ = pin v := by
  rw [pin,conjTranspose_vecMulVec,star_star]

variable [Fintype W]

theorem pin_mul (hv : star v ⬝ᵥ v = 1) : pin v * pin v = pin v := by
  rw [pin,vecMulVec_mul_vecMulVec,hv,one_smul]

theorem pin_trace (hv : star v ⬝ᵥ v = 1) : (pin v).trace = 1 := by
  rw [pin,trace_vecMulVec,dotProduct_comm,hv]

theorem pin_rank (hv : star v ⬝ᵥ v = 1) : (pin v).rank = 1 := by
  apply le_antisymm (rank_vecMulVec_le _ _)
  by_contra! he
  have hz : (pin v).rank = 0 := Nat.lt_one_iff.mp he
  have hh := carries_rank (pin v)
  rw [hz] at hh
  obtain ⟨A,B,h⟩ := hh
  have h0 : pin v = 0 := by
    rw [h]
    ext i j
    simp [Matrix.mul_apply]
  have ht := pin_trace hv
  rw [h0,trace_zero] at ht
  exact zero_ne_one ht

theorem pin_read (v : W → ℂ) (M : Matrix W W ℂ) :
    (pin v * M).trace = value v M := by
  rw [pin,vecMulVec_mul,trace_vecMulVec,dotProduct_comm,value,dotProduct_mulVec]

variable [DecidableEq W]

def reflection (v : W → ℂ) := (1 : Matrix W W ℂ) - pin v - pin v

theorem reflection_two (hv : star v ⬝ᵥ v = 1) : reflection v ^ 2 = 1 := by
  simp only [reflection,pow_two,sub_mul,mul_sub,one_mul,mul_one,pin_mul hv]
  abel

theorem reflection_unitary (hv : star v ⬝ᵥ v = 1) :
    (reflection v)ᴴ * reflection v = 1 := by
  have he : (reflection v)ᴴ = reflection v := by simp [reflection,pin_self]
  rw [he,← pow_two,reflection_two hv]

theorem reflection_trace (hv : star v ⬝ᵥ v = 1) :
    (reflection v).trace = (Fintype.card W : ℂ) - 2 := by
  rw [reflection,trace_sub,trace_sub,trace_one,pin_trace hv]
  ring

def joint (R M : Matrix W W ℂ) : ℂ := (M.trace - (R*M).trace)/2

theorem joint_eq (v : W → ℂ) (M : Matrix W W ℂ) :
    joint (reflection v) M = value v M := by
  rw [joint,reflection,sub_mul,sub_mul,one_mul,trace_sub,trace_sub,pin_read]
  ring

theorem joint_conjugate (A : GL W ℂ) (R M : Matrix W W ℂ) :
    joint (A.val * R * (A⁻¹).val) (A.val * M * (A⁻¹).val) = joint R M := by
  have he (B : Matrix W W ℂ) : (A.val * B * (A⁻¹).val).trace = B.trace := by
    rw [trace_mul_comm,← Matrix.mul_assoc,Units.inv_mul,one_mul]
  have hm : A.val * R * (A⁻¹).val * (A.val * M * (A⁻¹).val) =
      A.val * (R*M) * (A⁻¹).val := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (A⁻¹).val A.val,Units.inv_mul,one_mul]
  rw [joint,hm,he,he,joint]

end QGCT.Marked
