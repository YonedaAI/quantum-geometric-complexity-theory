module

public import QGCT.Cycles.SignedRealization
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Projection and variation of an integer table

Each signed discrepancy is considered with the sign of the observed
pattern removed. Its absolute value is unchanged.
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

namespace Boundary

variable {T U V : Finset α} {i j : α} {c a : Weights α} {b : ℤ} {d : ℕ}

def valAt (c : Weights α) (T U : Finset α) : ℤ :=
  ∑ V∈T.powerset, if U ⊆ V then c V else 0

def cost (c : Weights α) (T : Finset α) : ℤ :=
  ∑ U∈T.powerset, |valAt c T U|

def MinOrder (c : Weights α) (d : ℕ) := ∀ U : Finset α, U.card<d → c U=0

def First (c : Weights α) (T : Finset α) := c T≠0 ∧ MinOrder c T.card

omit [Fintype α] in
theorem valAt_top (c : Weights α) (T : Finset α) : valAt c T T=c T := by
  rw [valAt,sum_eq_single_of_mem T (mem_powerset.mpr Subset.rfl)]
  · simp
  exact fun U hu hn => ite_eq_right (fun h => hn (Subset.antisymm (mem_powerset.mp hu) h))

omit [Fintype α] in
theorem valAt_sub (c a : Weights α) (T U : Finset α) :
    valAt (c-a) T U=valAt c T U-valAt a T U := by
  simp only [valAt,Pi.sub_apply,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro V _
  split <;> simp

theorem cost_all (c : Weights α) : cost c univ=mass (transform c) := by
  simp only [cost,powerset_univ,mass_transform,Finset.sum_filter,valAt]

omit [Fintype α] in
theorem valAt_insert (c : Weights α) (hi : i∉T) :
    valAt c (insert i T) U=valAt c T U+valAt c (insert i T) (insert i U) := by
  rw [valAt,valAt,valAt,sum_powerset_insert hi,sum_powerset_insert hi]
  have he (V : Finset α) (hv : V∈T.powerset) : ¬ insert i U ⊆ V :=
    fun h => hi (mem_powerset.mp hv (h (mem_insert_self _ _)))
  rw [sum_eq_zero (f:=fun V => if insert i U ⊆ V then c V else 0)
    (fun V hv => ite_eq_right (he V hv)),zero_add]
  congr 1
  exact sum_congr rfl fun V _ => by simp [insert_subset_iff]

omit [Fintype α] in
theorem cost_insert (c : Weights α) (hi : i∉T) :
    cost c (insert i T) = ∑ U∈T.powerset,
      (|valAt c (insert i T) U|+|valAt c (insert i T) (insert i U)|) := by
  rw [cost,sum_powerset_insert hi,sum_add_distrib]

omit [Fintype α] in
theorem cost_mono (c : Weights α) (h : T⊆V) : cost c T≤cost c V := by
  rw [← sdiff_union_of_subset h]
  generalize V\T=W
  induction W using Finset.induction_on with
  | empty => simp
  | @insert i W hi ih =>
    rw [insert_union]
    by_cases ht : i∈T
    · rwa [insert_eq_of_mem (mem_union_right W ht)]
    have hn : i∉W∪T := by simp [hi,ht]
    apply ih.trans
    rw [cost_insert c hn]
    apply sum_le_sum
    intro U _
    have hh := valAt_insert (U:=U) c hn
    rw [eq_sub_of_add_eq hh.symm]
    exact abs_sub _ _

omit [Fintype α] in
theorem MinOrder.eq (h : MinOrder c d) (ht : T.card≤d) (hu : U⊆T) :
    valAt c T U=c T := by
  rw [valAt,sum_eq_single_of_mem T (mem_powerset.mpr Subset.rfl),ite_eq_left hu]
  intro V hv hn
  have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hv,hn⟩)
  simp [h V (hl.trans_le ht)]

omit [Fintype α] in
theorem First.cost_eq (h : First c T) :
    cost c T=2^T.card*|c T| := by
  unfold cost
  have he (U) (hu : U∈T.powerset) : |valAt c T U|=|c T| :=
    congrArg abs (h.2.eq le_rfl (mem_powerset.mp hu))
  rw [sum_congr rfl he,sum_const,card_powerset,nsmul_eq_mul]
  push_cast
  rfl

omit [Fintype α] in
theorem First.cost_le (h : First c T) (ht : T⊆V) : 2^T.card ≤ cost c V := by
  apply le_trans _ (cost_mono c ht)
  rw [h.cost_eq]
  have he : 1≤|c T| := by
    have hn := h.1
    rw [abs_eq_max_neg]
    omega
  simpa using mul_le_mul_of_nonneg_left he (by positivity : (0:ℤ)≤2^T.card)


omit [Fintype α] in
theorem cost_positive (h : MinOrder c d) (hn : valAt c T U ≠ 0) : 2^d ≤ cost c T := by
  obtain ⟨V,hv,hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h' : c V ≠ 0 := fun he => hne (by simp [he])
  let P := T.powerset.filter fun X => c X≠0
  obtain ⟨W,hw,hmin⟩ := P.exists_min_image Finset.card ⟨V,mem_filter.mpr ⟨hv,h'⟩⟩
  obtain ⟨hw',h₀⟩ := mem_filter.mp hw
  have hl : d ≤ W.card := le_of_not_gt (fun hh => h₀ (h W hh))
  have hx (X) (hX : X∈W.powerset) : valAt c W X=c W := by
    rw [valAt,sum_eq_single_of_mem W (mem_powerset.mpr Subset.rfl),
      ite_eq_left (mem_powerset.mp hX)]
    intro Y hY hy
    have hs := mem_powerset.mp hY
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hy⟩)
    have hz : c Y=0 := by
      by_contra he
      exact not_le.mpr hlt (hmin _ (mem_filter.mpr
        ⟨mem_powerset.mpr (hs.trans (mem_powerset.mp hw')),he⟩))
    simp [hz]
  apply le_trans (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hl)
  apply le_trans _ (cost_mono c (mem_powerset.mp hw'))
  have he : 1≤|c W| := by rw [abs_eq_max_neg];omega
  calc
    _ = ∑ _∈W.powerset, (1:ℤ) := by simp
    _ ≤ _ := sum_le_sum (fun X hX => by rwa [hx X hX])

end Boundary

end Signed

end Switching

end QGCT.Cycles
