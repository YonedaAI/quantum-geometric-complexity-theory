module

public import QGCT.Masking.QueryVectorEncoder

/-!
# A polynomial evaluation encodes every vector-valued table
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

variable {K : Type*} [Field K] [Algebra (ZMod 2) K] (B : BinaryBasis j K)

def seed (k : ℕ) : Encoder (k*j+j) j where
  base x i := evaluationBit B i k x
  mask := fun _ => true
  read := argumentWord k j
  embed y := Fin.append (fun _ : Fin (k*j) => false) y
  read_wire i := .inr ⟨Fin.natAdd (k*j) i,fun _ => rfl⟩
  embed_wire i := by
    cases i using Fin.addCases with
    | left i => exact .inl (fun _ => Fin.append_left ..)
    | right i => exact .inr ⟨i,fun _ => Fin.append_right ..⟩
  section_id y := back_append (fun _ : Fin (k*j) => false) y
  active _ := rfl
  zero y := by
    funext i
    have h := masked_zero B i k (fun _ => false) y
    rw [masked_false] at h
    exact h

theorem seed_same {a b : BitString (k*j+j)}
    (he : argumentWord k j a = argumentWord k j b) : (seed B k).Same a b := by
  intro x
  exact ⟨rfl,congrArg (fun v => shift v (argumentWord k j x)) he⟩

/-- The polynomial offset is chosen as a function of the translated
argument word. This supplies a common permutation for the full output. -/
theorem seed_adjusts (k : ℕ) : (seed B k).Adjusts k := by
  intro d hd xs U D hD
  let T (v : BitString j) := D ((seed B k).embed v)
  have hT (a : BitString (k*j+j)) : T (argumentWord k j a) = D a :=
    hD _ _ (seed_same B ((seed B k).section_id _))
  let ys (v : BitString j) (i : Fin d) := shift v (argumentWord k j (xs i))
  let target (v : BitString j) (y : K) := encode B (shift (T v) (U ((encode B).symm y)))
  choose δ hδ using fun v => exists_evaluate_eq (fun i => encode B (ys v i)) hd (target v)
  refine ⟨(adjust_involutive B δ).toPerm _,fun a => seed_same B (argumentWord_adjust B δ a),
    fun a i t => ?_⟩
  let y := argumentWord k j (shift a (xs i))
  have he : evaluate (δ (argumentWord k j a)) (encode B y) = target (argumentWord k j a) (encode B y) :=
    hδ (argumentWord k j a) i
  change evaluationBit B t k (shift (QGCT.Masking.adjust B δ a) (xs i)) =
    ((evaluationBit B t k (shift a (xs i)) ^^ (true && U y t)) ^^ D a t)
  rw [adjust_evaluation,he]
  simp only [target,Equiv.symm_apply_apply,coord_encode,hT,shift,Bool.true_and,Bool.xor_assoc]

theorem seed_size (k : ℕ) (i : Fin j) : size ((seed B k).wire i).base ≤ evalCost j k :=
  complexity_evaluationBit B i k

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
