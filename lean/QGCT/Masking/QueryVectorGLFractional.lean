module

public import QGCT.Masking.QueryVectorGLPriorities

/-!
# Rank obstruction weighted by the number of distinct labels per reference column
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

open Matrix QGCT.GeometricComplexity
namespace Fiber

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {F G : I → J} {U : GL I K} {V : Matrix I I K}

variable [Fintype J] [DecidableEq J]

/-- The reference can use arbitrary coefficients on its allowed row labels.
Only the indicated columns are required to avoid the matching labels. -/
theorem LabelSupport.weighted (hu : LabelSupport F G U.val)
    (S : Finset I) (A : I → Finset J)
    (hm : ∀ x ∈ S, F x ∉ A x)
    (hv : ∀ x ∈ S, ∀ y, V y x ≠ 0 → G y ∈ A x) :
    ∑ x ∈ S, (1:ℝ)/((#(A x):ℝ)+1) ≤ (U.val-V).rank := by
  let P := fun x => leads (insert (F x) (A x)) (F x)
  let f := fun x σ => if P x σ then (1:ℝ) else 0
  let m := Fintype.card (Equiv.Perm J)
  have hc (x) (hx : x∈S) : (m:ℝ)*(1/((#(A x):ℝ)+1)) ≤ ∑ σ, f x σ := by
    have hh : m ≤ #(insert (F x) (A x)) * #(univ.filter (P x)) :=
      lead_count (mem_insert_self ..)
    rw [card_insert_of_notMem (hm x hx),mul_comm] at hh
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    have he : ∑ σ, f x σ = (#(univ.filter (P x)):ℝ) := by
      unfold f
      rw [← sum_filter]
      simp
    rw [he]
    exact_mod_cast hh
  have hr (σ) : ∑ x ∈ S, f x σ ≤ (U.val-V).rank := by
    have ht : #(S.filter fun x => P x σ) ≤ (U.val-V).rank := by
      apply hu.below (priority σ)
      intro x hx y hy
      obtain ⟨hs,hx⟩ := mem_filter.mp hx
      have hh := hv x hs y hy
      exact priority_lt hx (mem_insert_of_mem hh) (fun he => hm x hs (he ▸ hh))
    unfold f
    rw [← sum_filter]
    simpa using Nat.cast_le (α:=ℝ) |>.mpr ht
  refine le_of_mul_le_mul_left ?_ (show 0 < (m:ℝ) by
    unfold m;exact_mod_cast Fintype.card_pos)
  rw [mul_sum]
  apply (sum_le_sum hc).trans
  rw [sum_comm]
  simpa [m] using (sum_le_sum (s:=univ) fun σ _ => hr σ)

theorem LabelSupport.bounded (hu : LabelSupport F G U.val)
    (S : Finset I) (A : I → Finset J)
    (hm : ∀ x ∈ S, F x ∉ A x)
    (hv : ∀ x ∈ S, ∀ y, V y x ≠ 0 → G y ∈ A x)
    (ha : ∀ x ∈ S, #(A x) ≤ m) :
    #S ≤ (m+1)*(U.val-V).rank := by
  have ht := hu.weighted S A hm hv
  have hh : (#S:ℝ) * (1/((m:ℝ)+1)) ≤ (U.val-V).rank := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum ?_) ht
    intro x hx
    gcongr
    exact ha x hx
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm] at hh
  exact_mod_cast hh


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
