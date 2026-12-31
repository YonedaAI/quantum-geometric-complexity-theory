module

public import QGCT.Cycles.SignedRealization

/-!
# Exact universality and a finite upper bound from minimal accepting sets
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Signed

open Profiles

variable {I : Type*} [Fintype α] [DecidableEq α]

variable {n : ℕ} {M : Set α → Prop}

/-- A finite family of sufficient sets. -/
def generated (F : Finset (Finset α)) (S : Set α) :=
  ∃ T∈F, (T:Set α) ⊆ S

def indicators (F : Finset (Finset α)) (T : Finset α) : ℤ := if T∈F then 1 else 0

omit [Fintype α] in
theorem generates_indicators (F : Finset (Finset α)) : Generates (indicators F) (generated F) := by
  intro S
  simp only [generated,indicators,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not]
  exact exists_congr (fun _ => and_comm)

theorem mass_indicators (F : Finset (Finset α)) :
    mass (transform (indicators F))=∑ U∈F, (2 : ℤ)^U.card := by
  rw [mass_transform]
  have h (T : Finset α) : |∑ U : Finset α with T ⊆ U, indicators F U| =
      ∑ U∈F, if T⊆U then (1:ℤ) else 0 := by
    rw [abs_of_nonneg (sum_nonneg (fun U _ => by unfold indicators;split <;> simp))]
    rw [Finset.sum_filter,← Finset.sum_filter_of_ne (p:=fun U => U∈F)
      (f:=fun U => if T ⊆ U then indicators F U else 0) (by
        intro x _ hx
        by_contra hn
        simp [indicators,hn] at hx)]
    simp only [filter_mem_eq_inter,univ_inter]
    exact sum_congr rfl fun U hu => by simp [indicators,hu]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [Finset.sum_boole,show univ.filter (fun T => T⊆U)=U.powerset by ext; simp,
    card_powerset,Nat.cast_pow,Nat.cast_ofNat]

theorem generated_price (F : Finset (Finset α)) (h : ∅∉F)
    (hn : ∑ T∈F, 2^(T.card-1) ≤ n) : Presents (generated F) n := by
  apply presents_iff.mpr
  refine ⟨indicators F,by simp [indicators,h],generates_indicators F,?_⟩
  rw [mass_indicators]
  have hc : ∑ T∈F, (2:ℤ)^T.card = 2*∑ T∈F, (2:ℤ)^(T.card-1) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro T ht
    have ht' : T≠∅ := by rintro rfl; contradiction
    have hp := card_pos.mpr (ne_empty_iff_nonempty.mp ht')
    rw [← pow_succ',Nat.sub_add_cancel hp]
  rw [hc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by norm_num)

def frontier (M : Set α → Prop) := univ.filter fun T : Finset α =>
  Minimal (fun U : Set α => M U) (T:Set α)

omit [DecidableEq α] in
theorem generated_frontier (hm : Monotone M) : generated (frontier M)=M := by
  funext S
  apply propext
  constructor
  · rintro ⟨T,ht,hs⟩
    exact hm hs (mem_filter.mp ht).2.1
  intro hs
  let U := {T : Set α | M T ∧ T⊆S}
  obtain ⟨T,⟨ht,hT⟩,hmin⟩ := (Set.toFinite U).exists_minimal ⟨S,hs,Set.Subset.rfl⟩
  refine ⟨T.toFinset,mem_filter.mpr ⟨mem_univ _,?_⟩,by simpa⟩
  rw [Set.coe_toFinset]
  exact ⟨ht,fun V hv hvt => hmin ⟨hv,hvt.trans hT⟩ hvt⟩

theorem frontier_price (hm : Monotone M) (h₀ : ¬M ∅)
    (hn : ∑ T∈frontier M, 2^(T.card-1) ≤ n) : Presents M n := by
  rw [← generated_frontier hm]
  exact generated_price _ (fun hh => h₀ (by simpa using (mem_filter.mp hh).2.1)) hn

theorem universality : (∃ n, Presents M n) ↔ Monotone M ∧ ¬M ∅ := by
  constructor
  · rintro ⟨n,f,g,rfl⟩
    refine ⟨fun S T hst hs ht => ?_,fun h => h ⟨1,by simp⟩⟩
    obtain ⟨π,hπ⟩ := ht
    exact hs ⟨π,fun i a ha => hπ i a (hst ha)⟩
  exact fun ⟨hm,h₀⟩ => ⟨_,frontier_price hm h₀ le_rfl⟩

end Signed

end Switching

end QGCT.Cycles
