module

public import QGCT.Cycles.SatOrientationRecovery

/-!
# The exact pair invariant written as correlations of raw coefficients

A shift is symmetric difference of input masks. No relation among
the two witness masks is imposed.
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

def shift (S J : Finset (Fin n)) : Finset (Fin n) :=
  subsetBits.symm (fun i => subsetBits S i ^^ subsetBits J i)

theorem shift_mem (S J : Finset (Fin n)) (i : Fin n) :
    i ∈ shift S J ↔ (i ∈ S ∧ i ∉ J) ∨ (i ∉ S ∧ i ∈ J) := by
  by_cases hs : i ∈ S <;> by_cases hj : i ∈ J <;> simp [shift,subsetBits,hs,hj]

theorem shift_walsh (x : BitString n) (S J : Finset (Fin n)) :
    walsh x (shift S J) = walsh x S * walsh x J := by
  obtain ⟨U,rfl⟩ := subsetBits.surjective x
  rw [walsh_subsetBits,walsh_subsetBits U S,walsh_subsetBits U J,shift,
    Equiv.apply_symm_apply]
  simp only [walsh,phaseSign_xor,prod_mul_distrib]

theorem shift_weight (J S A : Finset (Fin n)) :
    weight (fun x => walsh x J) S A = if shift S J = A then 1 else 0 := by
  rw [weight,reciprocal,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,characters,Matrix.of_apply,
    ← shift_walsh _ S J]
  rw [walsh_dual,Fintype.card_fin]
  split <;> simp

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


def correlation (B : Description) (J T U : Finset (Fin n)) :=
  ∑ S : Finset (Fin n), coefficients h s B n S T * coefficients h s B n (shift S J) U

theorem profile_correlation (B : Description) (J T U : Finset (Fin n)) :
    profile h s B (fun x => walsh x J) T U = correlation h s B J T U := by
  rw [profile,Matrix.mul_assoc,Matrix.mul_apply,correlation]
  apply sum_congr rfl
  intro S _
  simp only [Matrix.transpose_apply,Matrix.mul_apply,shift_weight,ite_mul,
    zero_mul,one_mul,sum_ite_eq,mem_univ,ite_true]

theorem correlation_iff (B D : Description) (n : ℕ) :
    (∀ J T U : Finset (Fin n), correlation h s B J T U = correlation h t D J T U) ↔
      Relates B D n := by
  rw [← profile_iff h s t]
  simp only [← profile_correlation]
  exact ⟨fun g J => Matrix.ext (g J),fun g J T U => congrArg (fun M => M T U) (g J)⟩

theorem PairData.correlation_eq (g : PairData B D) (J T U : Finset (Fin n)) :
    correlation h s B J T U = correlation h t D J T U :=
  (correlation_iff h s t B D n).mpr (g.relates n) J T U

end Orientation

end PrefixGeometry

end QGCT.Cycles
