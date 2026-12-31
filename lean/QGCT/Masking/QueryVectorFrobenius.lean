module

public import QGCT.Masking.QueryVectorSlotDistance
public import QGCT.Langlands.ArithmeticActive

/-!
# Rank distance scales with the full tensor-induced Frobenius dimension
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

open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

def activeSlots := univ.filter fun i : Q => active h (s.transition (frob K p l) i)

theorem activeSlots_nonempty : (activeSlots h s).Nonempty :=
  card_pos.mp (activeWeight_odd h s).pos

def signsOf (F : W → I → Bool) : Matrix W I ℂ := Matrix.of fun x i => phaseSign (F x i)

def operators (F : W → I → Bool) (i : I) : Matrix (Q → W) (Q → W) ℂ :=
  (probeFrob h s (fun x => F x i)).val

def unsigned (W : Type*) [Fintype W] [DecidableEq W] : Matrix (Q → W) (Q → W) ℂ :=
  ((probeFrob h s (fun _ : W => false))⁻¹).val

theorem operator_encoding (F : W → I → Bool) :
    Encodes id (fun i => operators h s F i * unsigned h s W)
      (slotProduct (activeSlots h s) (signsOf F)) := by
  intro x y i
  let f := fun x => F x i
  change (relativeFrob h s f).val x y = _
  rw [relativeFrob_tensor,tensorGL_val,twistedTensor_apply]
  by_cases he : x=y
  · subst y
    rw [ite_eq_left rfl,slotProduct,Matrix.of_apply,activeSlots,prod_filter]
    apply prod_congr rfl
    intro a _
    rw [Equiv.Perm.one_apply,probeParameter_active]
    split <;> simp [Phase.matrix,f,signsOf,phaseSign]
  rw [ite_eq_right he]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ j) (probeParameter_offDiagonal h f _ hj)

def amplified (N d r : ℕ) := N^(d-1)*(r+1)-1

variable [Fintype I] [Fintype L] {r : ℕ}

omit [DecidableEq W] in
theorem combination_mul (P : I → Matrix W W ℂ) (u : I → ℂ) (D : Matrix W W ℂ) :
    combination P u * D = combination (fun i => P i * D) u := by
  simp only [combination,Matrix.sum_mul,Matrix.smul_mul]

theorem DistanceMod.frobenius [Nonempty W] {F : W → I → Bool} {G : W → L → Bool}
    (hd : DistanceMod r (signsOf F) (signsOf G)) :
    OperatorDistance (amplified (Fintype.card W) (Fintype.card Q) r)
      (operators h s F) (operators h s G) := by
  have ha (x : W) (i : I) : signsOf F x i ≠ 0 := by
    cases hx : F x i <;> norm_num [signsOf,hx,phaseSign]
  have hh := (hd.slots (activeSlots_nonempty h s) ha).operator
    (operator_encoding h s F) (operator_encoding h s G)
  intro u hu v
  apply lt_of_lt_of_le _ (Matrix.rank_mul_le_left _ (unsigned h s W))
  rw [sub_mul,combination_mul,combination_mul]
  exact hh u hu v

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
