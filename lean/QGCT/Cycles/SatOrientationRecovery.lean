module

public import QGCT.Cycles.SatOrientationWeights

/-!
# Recovering the pointwise pair products from twisted Gram matrices
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Orientation

open Cslib.Logic.PL
variable {A B D : Description} {R : List Bool → Bool}

open Anchor (characters)
open QGCT.Langlands.Arithmetic

theorem unweight {J : Type*} (A : Matrix (BitString n) J ℂ) :
    reciprocal n * ((characters n).transpose * A) = A := by
  rw [← Matrix.mul_assoc,left_inverse,Matrix.one_mul]

theorem sum_characters {J : Type*} (A : Matrix (BitString n) J ℂ) :
    characters n * ((characters n).transpose * A) = (2:ℂ)^n • A := by
  have he : (2:ℂ)^n • reciprocal n = characters n := by
    rw [reciprocal,smul_inv_smul₀ (by positivity)]
  nth_rw 1 [← he]
  rw [Matrix.smul_mul,unweight]

theorem pull_columns {J : Type*} (A : Matrix J (BitString n) ℂ) :
    A * characters n * (reciprocal n).transpose = A := by
  rw [Matrix.mul_assoc]
  have h := congrArg Matrix.transpose (left_inverse n)
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] at h
  rw [h,Matrix.mul_one]

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


theorem profile_pull (B : Description) (u : BitString n → ℂ) :
    reciprocal n * profile h s B u * (reciprocal n).transpose =
      ((Nat.card k : ℂ) * (Nat.card k : ℂ) * (2:ℂ)^n) •
        ((array B n).transpose * Matrix.diagonal u * array B n) := by
  have he : profile h s B u =
      (Nat.card k : ℂ) • ((Nat.card k : ℂ) • ((2:ℂ)^n •
        ((characters n).transpose *
          ((array B n).transpose * Matrix.diagonal u * array B n) * characters n))) := by
    simp only [profile,weight,coeff_eq,Matrix.transpose_smul,Matrix.transpose_mul,
      Matrix.transpose_transpose,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,
      unweight,sum_characters]
  rw [he]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc (characters n).transpose,
    unweight,pull_columns,smul_smul,mul_assoc]

theorem profile_entry (B : Description) (u : BitString n → ℂ) (v w : BitString n) :
    (reciprocal n * profile h s B u * (reciprocal n).transpose) v w =
      ((Nat.card k : ℂ) * (Nat.card k : ℂ) * (2:ℂ)^n) *
        ∑ x, u x * phaseSign (rows B n x v ^^ rows B n x w) := by
  rw [profile_pull,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [Matrix.mul_diagonal,Matrix.transpose_apply,phaseSign_xor]
  simp only [array,Matrix.of_apply]
  ring

theorem profile_cancel (g : ∀ J : Finset (Fin n),
    profile h s B (fun x => walsh x J) = profile h t D (fun x => walsh x J)) :
    Relates B D n := by
  intro x v w
  let f (A : Description) (z : BitString n) := rows A n z v ^^ rows A n z w
  have he (J : Finset (Fin n)) : inputMoment (f B) J = inputMoment (f D) J := by
    let u (y : BitString n) := walsh y J
    have hg := profile_entry h s B u v w
    rw [show profile h s B u = profile h t D u from g J,profile_entry] at hg
    have hn : (Nat.card k : ℂ) * (Nat.card k : ℂ) * (2:ℂ)^n ≠ 0 := by
      have hp : (Nat.card k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      exact mul_ne_zero (mul_ne_zero hp hp) (by positivity)
    simp only [inputMoment,f,mul_comm (phaseSign _) (walsh _ _)]
    exact (mul_left_cancel₀ hn hg).symm
  have ip := inputMoment_inversion (f B) x
  simp_rw [he] at ip
  rw [inputMoment_inversion] at ip
  have eq := mul_left_cancel₀ (show (2:ℂ)^Fintype.card (Fin n) ≠ 0 by positivity) ip
  have inj : Function.Injective phaseSign := by
    intro a b he
    cases a <;> cases b <;> norm_num [phaseSign] at *
  exact inj eq

theorem profile_iff (B D : Description) (n : ℕ) :
    (∀ J : Finset (Fin n), profile h s B (fun x => walsh x J) =
      profile h t D (fun x => walsh x J)) ↔ Relates B D n :=
  ⟨profile_cancel h s t,fun g _ => g.profile_eq h s t _⟩

end Orientation

end PrefixGeometry

end QGCT.Cycles
