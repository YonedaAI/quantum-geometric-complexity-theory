module

public import QGCT.Masking.QueryVectorGLSubprojection

/-!
# An explicit idempotent with prescribed diagonal and proper trace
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

namespace CyclicProjection

variable {σ : Equiv.Perm I} {P A B : Matrix I I ℂ}

/-- Given a proper positive rank and arbitrary complex diagonal of that total,
the factors below satisfy `Y X = I` and `diag(X Y) = d`. -/
theorem prescribed_diagonal {r : ℕ} (hr : 0<r) (ht : r<Fintype.card I)
    (d : I → ℂ) (hd : ∑ i, d i = (r:ℂ)) :
    ∃ P : Matrix I I ℂ, P*P=P ∧ ∀ i, P i i = d i := by
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq (show r≤#(univ : Finset I) by
    rw [card_univ];exact ht.le)
  let v := fun i => 1-d i
  let T := Sᶜ
  have hT : 0<T.card := by rw [show T=Sᶜ from rfl,card_compl,hs];omega
  let D := ∑ i ∈ T, d i
  have hv : ∑ i ∈ S, v i = D := by
    unfold v D T
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,hs,
      ← hd,← sum_add_sum_compl S d,add_sub_cancel_left]
  let w := fun i j => v i / T.card + (d j - D / T.card)/r
  have hw (i) : ∑ j ∈ T, w i j = v i := by
    unfold w
    rw [sum_add_distrib,sum_const,← sum_div,sum_sub_distrib,sum_const,
      nsmul_eq_mul,nsmul_eq_mul]
    change _ + (D - _) / _ = _
    field_simp
    ring
  have hw' (j) : ∑ i ∈ S, w i j = d j := by
    unfold w
    rw [sum_add_distrib,← sum_div,hv,sum_const,nsmul_eq_mul,hs]
    field_simp
    ring
  let X : Matrix I S ℂ := Matrix.of fun i j =>
    if i ∈ S then (if i=j.val then 1 else 0) else 1
  let Y : Matrix S I ℂ := Matrix.of fun i j =>
    if j ∈ S then ((if j=i.val then 1 else 0) - v i) else w i j
  have hYX : Y*X=1 := by
    ext i j
    rw [Matrix.mul_apply,← sum_add_sum_compl S]
    have hh : ∑ t ∈ S, Y i t * X t j = (if j.val=i.val then 1 else 0) - v i := by
      calc
        _ = ∑ t ∈ S, if t=j.val then ((if t=i.val then 1 else 0) - v i) else 0 := by
          apply sum_congr rfl
          intro t ht
          simp [X,Y,ht,mul_ite]
        _ = _ := by simp
    have hh' : ∑ t ∈ T, Y i t * X t j = v i := by
      rw [← hw]
      apply sum_congr rfl
      intro t ht
      simp [X,Y,mem_compl.mp ht]
    rw [hh,hh',sub_add_cancel,Matrix.one_apply]
    by_cases he : i=j
    · simp [he]
    simp [he,show j.val≠i.val from fun h => he (Subtype.ext h.symm)]
  refine ⟨X*Y,by rw [Matrix.mul_assoc,← Matrix.mul_assoc Y,hYX,Matrix.one_mul],?_⟩
  intro i
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ S
  · let a : S := ⟨i,hi⟩
    have ha (t : S) : i=t.val ↔ a=t := ⟨fun h => Subtype.ext h,fun h =>
      congrArg Subtype.val h⟩
    simp [X,Y,hi,ha,ite_mul,v,a]
  simpa only [X,Y,Matrix.of_apply,hi,ite_false,one_mul] using
    (S.sum_subtype (p:=fun x => x∈S) (fun _ => Iff.rfl) (fun t => w t i)).symm.trans (hw' i)


end CyclicProjection

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
