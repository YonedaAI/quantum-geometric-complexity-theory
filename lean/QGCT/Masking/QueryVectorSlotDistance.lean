module

public import QGCT.Masking.QueryVectorSignColumns

/-!
# Minimum distance along one active tensor slot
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

variable {K I J L D : Type*} [Field K] [Fintype I] [Fintype J] [Fintype L] [Fintype D]
    [DecidableEq D] {r : ℕ} {A : Matrix I J K} {B : Matrix I L K}
    {S : Finset D} {i : D}

def slotProduct (S : Finset D) (A : Matrix I J K) : Matrix (D → I) J K :=
  Matrix.of fun x j => ∏ i ∈ S, A (x i) j

abbrev Others (i : D) (I : Type*) := {t : D // t ≠ i} → I

def placeSlot (i : D) (y : Others i I) (x : I) : D → I :=
  (Equiv.piSplitAt i (fun _ => I)).symm (x,y)

def weights (S : Finset D) (i : D) (A : Matrix I J K) (y : Others i I) (u : J → K) : J → K :=
  fun j => (∏ t ∈ S.erase i, if h : t=i then 1 else A (y ⟨t,h⟩) j) * u j

omit [Fintype I] [Fintype D] in
theorem slot_eval (hi : i∈S) (A : Matrix I J K) (y : Others i I) (u : J → K) (x : I) :
    (slotProduct S A).mulVec u (placeSlot i y x) = A.mulVec (weights S i A y u) x := by
  unfold Matrix.mulVec dotProduct
  apply sum_congr rfl
  intro j _
  simp only [slotProduct,Matrix.of_apply]
  rw [← mul_prod_erase _ _ hi,weights,mul_assoc]
  have hx : placeSlot i y x i = x := by simp [placeSlot,Equiv.piSplitAt_symm_apply]
  rw [hx]
  congr 2
  apply prod_congr rfl
  intro t ht
  simp [placeSlot,Equiv.piSplitAt_symm_apply,(mem_erase.mp ht).1]

omit [Fintype I] [Fintype D] [Fintype J] in
theorem weights_nonzero (h : ∀ x j, A x j ≠ 0) {u : J → K} (hu : u≠0)
    (S : Finset D) (i : D) (y : Others i I) : weights S i A y u ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  intro he
  apply (mul_ne_zero (prod_ne_zero_iff.mpr ?_) hj) (congrFun he j)
  intro t _
  split
  · exact one_ne_zero
  exact h _ _

theorem count_slots (i : D) (P : (D → I) → Prop) [DecidablePred P]
    (hp : ∀ y : Others i I, r+1 ≤ #{x | P (placeSlot i y x)}) :
    (Fintype.card I)^(Fintype.card D-1)*(r+1) ≤ #{x | P x} := by
  have ht := sum_le_sum (s:=univ) (fun y _ => hp y)
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at ht
  have hc : Fintype.card (Others i I) = (Fintype.card I)^(Fintype.card D-1) := by
    rw [Fintype.card_fun,Fintype.card_subtype_compl]
    simp
  rw [hc] at ht
  apply ht.trans_eq
  simp only [card_filter]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Equiv.piSplitAt i (fun _ => I)).symm)
    _ _ (by rintro ⟨y,x⟩;rfl)

theorem DistanceMod.slots [Nonempty I] (h : DistanceMod r A B) (hs : S.Nonempty)
    (ha : ∀ x j, A x j ≠ 0) :
    DistanceMod ((Fintype.card I)^(Fintype.card D-1)*(r+1)-1)
      (slotProduct S A) (slotProduct S B) := by
  obtain ⟨i,hi⟩ := hs
  intro u hu v
  have hp : 0 < Fintype.card I^(Fintype.card D-1)*(r+1) := by positivity
  let P := fun x => (slotProduct S A).mulVec u x ≠ (slotProduct S B).mulVec v x
  have ht : ∀ y : Others i I, r+1 ≤ #{x | P (placeSlot i y x)} := by
    intro y
    simp only [P,slot_eval hi]
    exact h _ (weights_nonzero ha hu S i y) (weights S i B y v)
  have hh := count_slots (r:=r) i P ht
  exact (Nat.sub_lt hp (by decide : 0<1)).trans_le hh

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
