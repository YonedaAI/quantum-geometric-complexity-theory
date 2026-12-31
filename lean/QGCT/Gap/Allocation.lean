module

public import QGCT.Gap.Sorting

/-!
# Executing an arbitrary integer multicover

One helper occurrence goes to a smallest pool. It produces each eligible
target not already there. Every target gate increases the total number
of target copies, so the entire execution costs at most the number of
requested copies plus the number of pair occurrences.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Finset Batch

variable {n N : ℕ} {F : Family n} {A B : Config n} {u : Pairs n}

def requests (F : Family n) (D : Pair n) (S : Pool n) :=
  F.filter fun T => Hit T D ∧ target T ∉ S

theorem allocate (F : Family n) (A : Config n) (hA : 0 < A.card) (D : Pair n) :
    ∃ B c, Stage A B c ∧ total F A + c ≤ total F B + 1 ∧
      ∀ T ∈ F, min A.card (occ A (target T) + if Hit T D then 1 else 0) ≤ occ B (target T) := by
  obtain ⟨S,Z,hs,he,hm⟩ := smallest A hA
  let J := requests F D S
  have hu (T) (ht : T ∈ J) : Hit T D := (mem_filter.mp ht).2.1
  obtain ⟨U,hb,hk,hv⟩ := gather_from S D hu
  let B : Config n := {U} + Z
  have hr : Stage A B (1+J.card) := by simpa [B] using hs.trans ((Stage.build hb).right Z)
  have hincr (T : Triple n) :
      occ A (target T) + (if T ∈ J then 1 else 0) ≤ occ B (target T) := by
    rw [← he]
    simp only [B, occ_add, occ_one]
    by_cases h : T ∈ J
    · have h₁ : target T ∉ S := (mem_filter.mp h).2.2
      simp [h,h₁,hv T h]
    by_cases h₁ : target T ∈ S
    · simp [h,h₁,hk h₁]
    simp [h,h₁]
  refine ⟨B,_,hr,?_,fun T ht => ?_⟩
  · have hc := sum_le_sum (s := F) (fun T _ => hincr T)
    have hj : F.filter (· ∈ J) = J := filter_mem_eq_inter |>.trans
      (inter_eq_right.mpr (filter_subset _ _))
    rw [sum_add_distrib,sum_boole,hj,Nat.cast_id] at hc
    unfold total
    omega
  · have hi := hincr T
    by_cases hx : Hit T D
    · rw [ite_eq_left hx]
      by_cases hy : target T ∈ S
      · have hh := (hm _).mp hy
        omega
      have hj : T ∈ J := mem_filter.mpr ⟨ht,hx,hy⟩
      rw [ite_eq_left hj] at hi
      omega
    rw [ite_eq_right hx]
    omega

theorem schedule (F : Family n) (N : ℕ) (hn : 0 < N) (u : Pairs n) :
    ∃ A c, Stage (N • {∅}) A c ∧ c ≤ total F A + u.card ∧
      ∀ T ∈ F, min N (multiplicity T u) ≤ occ A (target T) := by
  induction u using Multiset.induction_on with
  | empty =>
    exact ⟨_,0,Stage.refl _,Nat.zero_le _,fun T _ => by simp [multiplicity]⟩
  | cons D u ih =>
    obtain ⟨A,c,hs,hc,ha⟩ := ih
    have hcard : A.card = N := by simpa using hs.card
    obtain ⟨B,d,ht,hd,hb⟩ := allocate F A (by omega) D
    refine ⟨B,_,hs.trans ht,?_,fun T hv => ?_⟩
    · rw [Multiset.card_cons]
      omega
    have h₁ := ha T hv
    have h₂ := hb T hv
    unfold multiplicity at h₁ ⊢
    rw [Multiset.countP_cons]
    omega

theorem Covers.upper (hu : Covers F N u) :
    batchCost (outputs F) N ≤ N * F.card + u.card := by
  by_cases hn : 0 < N
  · obtain ⟨A,c,hc,hb,ha⟩ := schedule F N hn u
    have hcard : A.card = N := by simpa using hc.card
    have hi : ready (∅ : Pool n) = inputs n := by simp [ready]
    unfold Stage at hc
    rw [Multiset.map_nsmul,Multiset.map_singleton,hi] at hc
    have h := ((seed_run n).smul N).trans hc
    rw [Nat.mul_zero,Nat.zero_add] at h
    have hp : Produces (outputs F) N c := by
      refine ⟨_,h,?_⟩
      intro S hs
      obtain ⟨U,hu',rfl⟩ := Multiset.mem_map.mp hs
      rintro _ ⟨T,ht,rfl⟩
      have hl := ha T ht
      have hl' := hu T ht
      have he := occ_le A (target T)
      exact Or.inl ((occ_full A _).mp (by omega) _ hu')
    apply (batchCost_le hp).trans
    have he := total_le F A
    rw [hcard] at he
    exact hb.trans (Nat.add_le_add_right he _)
  · have he := batchCost_upper (outputs F) N
    rw [Nat.eq_zero_of_not_pos hn,Nat.zero_mul] at he ⊢
    exact he.trans (Nat.zero_le _)

end QGCT.Gap.Cover
