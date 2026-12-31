module

public import QGCT.Masking.QueryVectorInvolutionRank

/-!
# Exact number of matching tensor labels in a product basis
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
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

def scalar (f : BooleanFunction n) : BitString n → BitString 1 := fun x _ => f x

variable [Fintype I] [DecidableEq I]

theorem all_equal (P : BitString n → Prop) [DecidablePred P] :
    #{z : R | ∀ i, P (z i)} = #{x | P x}^Fintype.card I := by
  let e : {z : R // ∀ i, P (z i)} ≃ (I → {x // P x}) := {
    toFun := fun z i => ⟨z.val i,z.property i⟩
    invFun := fun z => ⟨fun i => (z i).val, fun i => (z i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hh := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_fun,Fintype.card_subtype] at hh
  exact hh

theorem lost (f g : BooleanFunction n) :
    #{z : R | labels (scalar f) z ≠ labels (scalar g) z} =
      (2^n)^Fintype.card I - (2^n-Noise.edits f g)^Fintype.card I := by
  have he : #{z : R | labels (scalar f) z = labels (scalar g) z} =
      #{z : R | ∀ i, f (z i) = g (z i)} := by
    apply congrArg Finset.card
    ext z
    simp [labels,scalar,funext_iff]
  have hm := card_filter_add_card_filter_not (s:=univ) (fun z : R =>
    labels (scalar f) z = labels (scalar g) z)
  rw [he,all_equal (fun x => f x = g x),card_univ,Fintype.card_fun,rows] at hm
  have hh := card_filter_add_card_filter_not (s:=univ) (fun x => f x = g x)
  rw [card_univ,rows] at hh
  have ht : 2^n - Noise.edits f g = #{x | f x = g x} := by
    unfold Noise.edits
    rw [← hh,Nat.add_sub_cancel]
  rw [ht,← hm,Nat.add_sub_cancel_left]

def lifted (e : Equiv.Perm (BitString n)) : Equiv.Perm R :=
  Equiv.piCongrRight (fun _ => e)

omit [Fintype I] [DecidableEq I] in
theorem lifted_involutive {e : Equiv.Perm (BitString n)} (he : Function.Involutive e) :
    Function.Involutive (lifted (I:=I) e) := by
  intro x
  exact funext fun i => he (x i)

theorem lifted_rank {K : Type*} [Field K] (f g : BooleanFunction n)
    (e : Equiv.Perm (BitString n)) (he : Function.Involutive e)
    (hf : ∀ x, e x = x ↔ f x = g x) :
    2*(QGCT.GeometricComplexity.basisMap K (lifted (I:=I) e) - 1).rank =
      (2^n)^Fintype.card I - (2^n-Noise.edits f g)^Fintype.card I := by
  rw [involution_rank _ (lifted_involutive he),← lost]
  apply congrArg Finset.card
  ext z
  rw [mem_filter,mem_filter]
  have hh : z = lifted e z ↔ labels (scalar f) z = labels (scalar g) z := by
    constructor
    · intro hz
      funext i _
      exact (hf _).mp (congrFun hz.symm i)
    intro hz
    exact funext fun i => ((hf _).mpr (congrFun (congrFun hz i) 0)).symm
  simp [hh]

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
