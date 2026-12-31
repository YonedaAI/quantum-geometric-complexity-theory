module

public import QGCT.Cycles.SignedCenter

/-!
# The exact central binomial expression for the minimum mass

Pairing the two choices of one coordinate gives a contribution
precisely when the majority changes sign.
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

namespace Codim
variable {R T : Finset α} {a b : α → ℤ} {z : ℤ}

def majority (k : ℕ) (T : Finset α) : ℤ := if k<2*T.card then 1 else -1

omit [Fintype α] in
theorem signed_card (h : T⊆R) :
    signed R (fun _ => 1) T = 2*(T.card : ℤ) - R.card := by
  have he (i : α) : (if i∈T then (1:ℤ) else -1)=2*(if i∈T then (1:ℤ) else 0)-1 := by
    split <;> norm_num
  simp only [signed,he,sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,sum_const,
    nsmul_eq_mul,mul_one,filter_mem_eq_inter,inter_eq_right.mpr h]

omit [Fintype α] in
theorem majority_expansion (h : T⊆R) :
    |signed R (fun _ => 1) T|=
      ∑ i∈R, majority R.card T * (if i∈T then 1 else -1) := by
  rw [← Finset.mul_sum]
  change _=majority R.card T * signed R (fun _ => 1) T
  rw [signed_card h,majority,abs_eq_max_neg]
  split <;> simp only [one_mul,neg_one_mul] <;> omega

omit [Fintype α] in
theorem pivotal_pair {i : α} (hi : i∉T) (k : ℕ) :
    majority k T * (if i∈T then 1 else -1) +
    majority k (insert i T) * (if i∈insert i T then 1 else -1) =
      if T.card=k/2 then 2 else 0 := by
  simp only [majority,card_insert_of_notMem hi,hi,mem_insert_self,↓reduceIte,
    mul_neg_one,mul_one]
  split_ifs <;> omega

omit [Fintype α] in
theorem majority_column {i : α} (hi : i∈R) :
    ∑ T∈R.powerset, majority R.card T * (if i∈T then 1 else -1) =
      2 * ((R.card-1).choose (R.card/2) : ℤ) := by
  let f (T : Finset α) := majority R.card T * (if i∈T then 1 else -1)
  change ∑ T∈R.powerset, f T=_
  have hh := sum_powerset_insert (notMem_erase i R) f
  rw [insert_erase hi,← sum_add_distrib] at hh
  rw [hh]
  calc
    _ = ∑ T∈(R.erase i).powerset, if T.card=R.card/2 then (2:ℤ) else 0 := by
      apply sum_congr rfl
      intro T hT
      exact pivotal_pair (notMem_mono (mem_powerset.mp hT) (notMem_erase i R)) _
    _ = _ := by
      rw [← Finset.sum_filter,← powersetCard_eq_filter,sum_const,card_powersetCard,
        card_erase_of_mem hi,nsmul_eq_mul,mul_comm]

omit [Fintype α] in
theorem integral_unit (R : Finset α) :
    integral R (fun _ => 1) 0=2 * (R.card : ℤ) * (R.card-1).choose (R.card/2) := by
  simp only [integral,zero_add]
  calc
    _ = ∑ T∈R.powerset, ∑ i∈R, majority R.card T * (if i∈T then 1 else -1) := by
      exact sum_congr rfl (fun T hT => majority_expansion (mem_powerset.mp hT))
    _ = ∑ _i∈R, 2 * ((R.card-1).choose (R.card/2) : ℤ) := by
      rw [sum_comm]
      exact sum_congr rfl fun _ hi => majority_column hi
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

/-- Twice the optimal common number of rows. -/
def volume (m k : ℕ) := 2^(m-k) * k * (k-1).choose (k/2)

theorem mass_canonical (R : Finset α) :
    mass (transform (canonical R)) = (volume (Fintype.card α) R.card : ℤ) := by
  have he := paired_exact R
  rw [integral_all,integral_unit] at he
  apply mul_left_cancel₀ (show (2:ℤ)≠0 by norm_num)
  rw [he,volume]
  push_cast
  ring

theorem exact_iff (hm : 2≤Fintype.card α) (hr : R.Nonempty) (n : ℕ) :
    Presents (covers R) n ↔ volume (Fintype.card α) R.card ≤ 2*n := by
  rw [presents_covers_iff hm hr,mass_canonical]
  norm_cast

end Codim

end Signed

end Switching

end QGCT.Cycles
