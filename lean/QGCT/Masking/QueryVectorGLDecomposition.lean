module

public import QGCT.Masking.QueryVectorGLCharges

/-!
# A weighted obstruction for decompositions through labelled intermediate spaces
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

variable {L : Type*}

/-- Average a sum of charges for successful source labels over all orders. -/
theorem lead_average {a b : ℕ}
    (S : Finset L) (f : L → J) (A : L → Finset J) (c : L → ℕ)
    (h : ∀ σ, a + ∑ i ∈ S with leads (insert (f i) (A i)) (f i) σ, c i ≤ b)
    (hm : ∀ i ∈ S, f i ∉ A i) :
    a + ∑ i ∈ S, (c i:ℝ)/((#(A i):ℝ)+1) ≤ (b:ℝ) := by
  let m := Fintype.card (Equiv.Perm J)
  let P := fun i => leads (insert (f i) (A i)) (f i)
  let q := fun i σ => if P i σ then (c i:ℝ) else 0
  have hx (i) (hi : i∈S) : (m:ℝ)*((c i:ℝ)/((#(A i):ℝ)+1)) ≤ ∑ σ, q i σ := by
    have hh : m ≤ #(insert (f i) (A i)) * #(univ.filter (P i)) :=
      lead_count (mem_insert_self ..)
    rw [card_insert_of_notMem (hm i hi)] at hh
    have hc := Nat.cast_le (α:=ℝ) |>.mpr hh
    push_cast at hc
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    unfold q
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (c i))]
  have hr (σ : Equiv.Perm J) : (a:ℝ) + ∑ i∈S, q i σ ≤ b := by
    unfold q
    rw [← sum_filter]
    exact_mod_cast h σ
  have ht := sum_le_sum (s:=univ) (fun σ _ => hr σ)
  rw [sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at ht
  refine le_of_mul_le_mul_left ?_ (show 0<(m:ℝ) by unfold m;exact_mod_cast Fintype.card_pos)
  rw [mul_add,mul_sum]
  apply (add_le_add le_rfl (sum_le_sum hx)).trans
  rw [sum_comm]
  exact ht

variable [Fintype L]

theorem LabelSupport.decomposition (hu : LabelSupport F G U.val)
    (S : Finset L) (f : L → J) (A : L → Finset J)
    (B : L → Matrix I I K) (c : L → ℕ) (hc : ∀ i, (B i).rank ≤ c i)
    (hm : ∀ i ∈ S, f i ∉ A i)
    (hv : ∀ i ∈ S, ∀ x y, B i y x ≠ 0 → F x = f i ∧ G y ∈ A i) :
    (Fintype.card I:ℝ) + ∑ i ∈ S, (c i:ℝ)/((#(A i):ℝ)+1) ≤
      ((U.val - ∑ i, B i).rank:ℝ) + ∑ i, (c i:ℝ) := by
  rw [← Nat.cast_sum,← Nat.cast_add]
  apply lead_average S f A c _ hm
  intro σ
  apply hu.charge (priority σ) _ B c hc
  intro i hi x y hy
  obtain ⟨hs,hl⟩ := mem_filter.mp hi
  obtain ⟨hx,hg⟩ := hv i hs x y hy
  rw [hx]
  exact priority_lt hl (mem_insert_of_mem hg) (fun he => hm i hs (he ▸ hg))


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
