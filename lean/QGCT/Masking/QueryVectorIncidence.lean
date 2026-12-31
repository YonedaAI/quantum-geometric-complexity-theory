module

public import QGCT.Masking.QueryVectorArithmetic

/-!
# Coupling by translated sites shared across all labels
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

def mismatches (F G : BitString n → BitString j) (S : Finset (BitString n))
    (a : BitString n) : ℝ :=
  ∑ x ∈ S, if F (shift a x) = G (shift a x) then 0 else 1

theorem mismatch_sum (F G : BitString n → BitString j) (S : Finset (BitString n)) :
    ∑ a, mismatches F G S a = #S * (edits F G:ℝ) := by
  have hh (x : BitString n) :
      (∑ a, if F (shift a x) = G (shift a x) then (0:ℝ) else 1) = edits F G := by
    rw [edits,← sum_boole]
    apply Fintype.sum_equiv (Rigidity.translate x)
    intro a
    rw [Rigidity.translate_apply,shift_comm x a]
    split_ifs <;> simp_all
  unfold mismatches
  rw [sum_comm]
  simp only [hh,sum_const,nsmul_eq_mul]

def collisions (F G : BitString n → BitString j) (S : Finset (BitString n))
    (a : Fin c → BitString n) := ∑ i, mismatches F G S (a i)

theorem collision_sum (F G : BitString n → BitString j) (S : Finset (BitString n)) (c : ℕ) :
    (∑ a : Fin c → BitString n, collisions F G S a)*2^n =
      c*(#S:ℝ)*edits F G*(2^n)^c := by
  unfold collisions
  rw [sum_coordinate_cost,mismatch_sum,mul_assoc (c:ℝ) _ (edits F G:ℝ)]

theorem mismatch_nonneg (F G : BitString n → BitString j) (S : Finset (BitString n))
    (a : BitString n) : 0 ≤ mismatches F G S a :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem collision_nonneg (F G : BitString n → BitString j) (S : Finset (BitString n))
    (a : Fin c → BitString n) : 0 ≤ collisions F G S a :=
  sum_nonneg fun _ _ => mismatch_nonneg ..

theorem Reader.coupling (R : Reader I n j c) (F G : BitString n → BitString j)
    (S : Finset (BitString n)) (a : Fin c → BitString n) :
    (∀ i, R.site i ∈ S → R.row F a i = R.row G a i) ∨ 1 ≤ collisions F G S a := by
  by_cases he : ∀ i, ∀ x ∈ S, F (shift (a i) x) = G (shift (a i) x)
  · exact Or.inl fun i hi => congrArg (R.read i) (funext fun u => he u _ hi)
  push Not at he
  obtain ⟨i,x,hx,hx'⟩ := he
  have hu : 1 ≤ mismatches F G S (a i) := by
    unfold mismatches
    apply le_trans _ (single_le_sum (fun y (_ : y ∈ S) =>
      show (0:ℝ) ≤ if F (shift (a i) y) = G (shift (a i) y) then 0 else 1 by
        split <;> norm_num) hx)
    simp [hx']
  exact Or.inr (hu.trans (single_le_sum (fun t _ => mismatch_nonneg F G S (a t)) (mem_univ i)))

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
