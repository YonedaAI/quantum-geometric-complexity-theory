module

public import QGCT.Masking.QueryVectorConditional

/-!
# A joint upper bound on scalar and field-linear conflicts per predecessor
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

variable {K : Type*} [Field K] {r : ℕ} {φ : BitString j → BitString n}
    {F G : BitString n → BitString j} {U V : Payload j} {J : Encoder n j}

set_option synthInstance.maxSize 512

def danger (φ : BitString j → BitString n) (k r : ℕ) (V : Payload j) :=
  ((univ : Finset (Frames n j k)).biUnion fun B => near (rowTest φ V B) r) ∪
    ((univ : Finset (Challenges n j k)).biUnion fun B => near (challenge φ V B) r)

def conflictCost (n j k : ℕ) := frameCost n j k + challengeCost n j k + 1

theorem many_near {I : Type*} [Fintype I] (P : I → BitString j → BitString j → Prop)
    (hP : ∀ i, Half (P i)) (hr : r≤2^j) (hl : 2^j≤2^l*r) :
    #(univ.biUnion fun i => near (P i) r) ≤ Fintype.card I * 2^((j-1)*2^j + (l+2)*r) := by
  apply (card_biUnion_le.trans (sum_le_sum (fun i _ => near_count (hP i) hr hl))).trans
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]

theorem danger_bound (φ : BitString j → BitString n) (k : ℕ) (V : Payload j)
    (hr : r≤2^j) (hl : 2^j≤2^l*r) :
    #(danger φ k r V) ≤ 2^(conflictCost n j k + ((j-1)*2^j + (l+2)*r)) := by
  have hf := many_near (rowTest (k:=k) φ V) (rowTest_half φ V) hr hl
  have hg := many_near (challenge (k:=k) φ V) (challenge_half φ V) hr hl
  apply ((card_union_le ..).trans (Nat.add_le_add hf hg)).trans
  rw [← add_mul,pow_add _ (conflictCost n j k)]
  apply Nat.mul_le_mul_right
  rw [conflictCost,pow_succ,mul_two]
  exact Nat.add_le_add ((frame_count ..).trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right ..))) ((challenge_count ..).trans (Nat.pow_le_pow_right
      (by decide) (Nat.le_add_left ..)))

theorem safe_of_not_danger (h : U ∉ danger φ k r V) :
    Clear φ k r U V ∧ Strong φ k r U V := by
  constructor
  · intro B
    by_contra! hh
    exact h (mem_union_left _ (mem_biUnion.mpr ⟨B,mem_univ _,mem_filter.mpr ⟨mem_univ _,hh⟩⟩))
  intro B
  by_contra! hh
  exact h (mem_union_right _ (mem_biUnion.mpr ⟨B,mem_univ _,mem_filter.mpr ⟨mem_univ _,hh⟩⟩))

theorem next_payload (φ : BitString j → BitString n) (hj : 0<j)
    (hr : r≤2^j) (hl : 2^j≤2^l*r)
    (hb : d + conflictCost n j k + (l+2)*r < 2^j)
    (hm : m≤2^d) (T : Fin m → Payload j) :
    ∃ U, ∀ i, Clear φ k r U (T i) ∧ Strong φ k r U (T i) := by
  let S := univ.biUnion fun i => danger φ k r (T i)
  have hs : #S < #(univ : Finset (Payload j)) := by
    apply lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum
      (fun i _ => danger_bound φ k (T i) hr hl)))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hm)
    rw [← pow_add,card_univ]
    change _ < Fintype.card (BitString j → BitString j)
    rw [Fintype.card_fun,rows,← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    rw [show j*2^j = (j-1)*2^j + 2^j from by
      rw [← Nat.succ_mul,show (j-1).succ=j by omega]]
    omega
  obtain ⟨U,_,hU⟩ := exists_mem_notMem_of_card_lt_card hs
  exact ⟨U,fun i => safe_of_not_danger (fun h => hU (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
