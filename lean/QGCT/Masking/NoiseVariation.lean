module

public import QGCT.Masking.NoiseStable

/-!
# Integer variation and overlapping sample patterns

Variation is the full sum of absolute count differences. Dividing
by twice the number of rows gives the usual total variation distance.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Positions.Stencil

namespace Noise

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    {R P : I → X → Bool} {S : Finset X} {d r : ℕ}

def variation (R P : I → X → Bool) (S : Finset X) : ℤ :=
  ∑ u ∈ supp R P S, |mass R P S u|

def Bounded (R P : I → X → Bool) (d r : ℕ) : Prop :=
  ∀ S, #S ≤ d → variation R P S ≤ r

theorem card_le_variation (R P : I → X → Bool) (S : Finset X) :
    (#(supp R P S) : ℤ) ≤ variation R P S := by
  calc
    _ = ∑ _u ∈ supp R P S, (1:ℤ) := by simp
    _ ≤ _ := sum_le_sum fun _ hu => Int.add_one_le_of_lt (abs_pos.mpr (mem_supp.mp hu))

theorem Bounded.sparse (h : Bounded R P d r) : Sparse R P d r := by
  intro S hs
  exact_mod_cast (card_le_variation _ _ _).trans (h S hs)

theorem difference_le (R P : I → X → Bool) (S : Finset X) (p : (X → Bool) → ℤ)
    (h : ∀ u, |p u| ≤ 1) :
    |∑ i, p (sample R S i) - ∑ i, p (sample P S i)| ≤ variation R P S := by
  rw [difference_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro u _
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (h u))

theorem overlap (h : variation R P S < 2 * Fintype.card I) :
    ∃ i j, sample R S i = sample P S j := by
  classical
  by_contra! hn
  let p : (X → Bool) → ℤ := fun u => if ∃ i, sample R S i = u then 1 else -1
  have hp (u) : |p u| ≤ 1 := by unfold p; split <;> norm_num
  have hh := (difference_le R P S p hp).trans_lt h
  have hr (i) : p (sample R S i) = 1 := ite_eq_left (by exact ⟨i,rfl⟩)
  have ht (j) : p (sample P S j) = -1 := ite_eq_right fun ⟨i,he⟩ => hn i j he
  simp only [hr,ht,sum_const,card_univ,nsmul_eq_mul,mul_one,mul_neg] at hh
  have := (le_abs_self _).trans_lt hh
  omega

theorem split_mixed (hs : Stable R P S d) (h : #S < d)
    {i j : I} (he : sample R S i = sample P S j) (hn : R i ≠ P j) :
    ∃ T, #T ≤ #S + 1 ∧ Stable R P T d ∧
      ∃ a b, sample R T a = sample P T b ∧ mass R P T (sample R T a) = 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  let T := insert x S
  have hst : S ⊆ T := subset_insert _ _
  have ht : #T ≤ #S + 1 := card_insert_le _ _
  have hh := hs T hst (ht.trans h)
  have hne : sample R T i ≠ sample P T j := by
    intro he
    exact hx (by simpa only [sample,T,clip_apply _ (mem_insert_self x S)] using congrFun he x)
  refine ⟨T,ht,hs.extends hst (ht.trans h),?_⟩
  by_cases h₁ : mass R P T (sample R T i) = 0
  · have hn : #{j | sample P T j = sample R T i} ≠ 0 := by
      have hp := card_pos.mpr (show (univ.filter fun a => sample R T a = sample R T i).Nonempty from
        ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
      simp only [mass,gap,count] at h₁
      omega
    obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    exact ⟨i,b,(mem_filter.mp hb).2.symm,h₁⟩
  have h₂ : mass R P T (sample P T j) = 0 := by
    by_contra hn'
    apply hne
    apply clip_inj hst hh (mem_supp.mpr h₁) (mem_supp.mpr hn')
    simp only [sample,clip_clip hst]
    exact he
  have hn : #{i | sample R T i = sample P T j} ≠ 0 := by
    have hp := card_pos.mpr (show (univ.filter fun b => sample P T b = sample P T j).Nonempty from
      ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    simp only [mass,gap,count] at h₂
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  have he' := (mem_filter.mp ha).2
  exact ⟨a,j,he',by rw [he',h₂]⟩

end Noise

end QGCT.Masking
