module

public import QGCT.Masking.QueryVectorGLAverages

/-!
# A prescribed diagonal in the centralizer of any finite permutation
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

open QGCT.Langlands

omit [DecidableEq I] in
theorem invariant_on_cycle {d : I → ℂ} (hd : ∀ i, d (σ i)=d i)
    {i j : I} (h : σ.SameCycle i j) : d i=d j := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,hd,ih]

/-- On a single cycle, invariance already forces the diagonal to be constant. -/
theorem single_cycle (hσ : ∀ i j, σ.SameCycle i j)
    {m : ℕ} (hl : m≤Fintype.card I) (d : I → ℂ)
    (hd : ∀ i, d (σ i)=d i) (ht : ∑ i, d i = (m:ℂ)) :
    ∃ C : Matrix I I ℂ, Stable σ C ∧ C*C=C ∧ ∀ i, C i i=d i := by
  have he : Matrix.trace (1:Matrix I I ℂ) = ((m+(Fintype.card I-m):ℕ):ℂ) := by
    rw [Matrix.trace_one,Nat.add_sub_of_le hl]
  obtain ⟨C,hC,hi,_,_,htr⟩ := (stable_one σ).subprojection (one_mul _) he
  refine ⟨C,hC,hi,fun i => ?_⟩
  have h1 (j : I) : C j j = C i i :=
    invariant_on_cycle (d:=fun x => C x x) (fun i => hC i i) (hσ j i)
  have h2 (j : I) : d j = d i := invariant_on_cycle hd (hσ j i)
  have hh : ∑ j, C j j = ∑ j, d j := htr.trans ht.symm
  have : Nonempty I := ⟨i⟩
  simp only [h1,h2,sum_const,card_univ,nsmul_eq_mul] at hh
  exact mul_left_cancel₀ (by positivity : (Fintype.card I:ℂ)≠0) hh

variable [Fintype J] [DecidableEq J] {π : I → J}

theorem multiple_cycles (hπ : Function.Surjective π) (hne : 1<Fintype.card J)
    (hs : ∀ i, π (σ i)=π i) (hc : ∀ i j, π i=π j → σ.SameCycle i j)
    {m : ℕ} (hm : 0<m) (hl : m<Fintype.card I) (d : I → ℂ)
    (hd : ∀ i, d (σ i)=d i) (ht : ∑ i, d i = (m:ℂ)) :
    ∃ C : Matrix I I ℂ, Stable σ C ∧ C*C=C ∧ ∀ i, C i i=d i := by
  let T := Fintype.card J
  let L := Fintype.card I
  let r := min m (T-1)
  let b := m-r
  have hT : T ≤ L := Fintype.card_le_of_surjective _ hπ
  have hr : 0<r := by unfold r T;omega
  have hr' : r<T := by unfold r T;omega
  have he : b+r=m := by unfold b r;omega
  have hb : b≤L-T := by unfold b r L T;omega
  let B : Matrix I I ℂ := 1 - fromQuotient π 1
  obtain ⟨hB,hii,htr,horth⟩ := complement hπ hs
  have hh : B.trace=((b+(L-T-b):ℕ):ℂ) := by
    rw [Nat.add_sub_of_le hb,Nat.cast_sub hT]
    exact htr
  obtain ⟨C,hC,hi,h1,h2,h3⟩ := hB.subprojection hii hh
  let f := fun i => d i - C i i
  let g := fun t => ∑ i ∈ labelClass π t, f i
  have hg : ∑ t, g t = (r:ℂ) := by
    unfold g labelClass
    rw [sum_fiberwise]
    unfold f
    rw [sum_sub_distrib,ht,← he,Nat.cast_add]
    change (b:ℂ) + r - C.trace = _
    rw [h3,add_sub_cancel_left]
  obtain ⟨A,hA,hg'⟩ := prescribed_diagonal hr hr' g hg
  let D := fromQuotient π A
  have hD : Stable σ D := quotient_stable hs A
  have hid : D*D=D := by unfold D;rw [quotient_mul hπ,hA]
  have hx : D*C=0 := by
    calc
      D*C = D*(B*C) := by rw [h1]
      _ = 0 := by rw [← mul_assoc,(horth A).2,zero_mul]
  have hy : C*D=0 := by
    calc
      C*D = (C*B)*D := by rw [h2]
      _ = 0 := by rw [mul_assoc,(horth A).1,mul_zero]
  refine ⟨C+D,hC.add hD,by rw [add_mul,mul_add,mul_add,hi,hy,hx,hid,
    zero_add,add_zero],fun i => ?_⟩
  have hf : g (π i) = (#(labelClass π (π i)):ℂ)*f i := by
    have hx : ∀ j ∈ labelClass π (π i), f j=f i := by
      intro j hj
      apply invariant_on_cycle _ (hc j i (mem_filter.mp hj).2)
      intro t
      unfold f
      rw [hC,hd]
    rw [show g (π i) = ∑ _ ∈ labelClass π (π i), f i from sum_congr rfl hx,
      sum_const,nsmul_eq_mul]
  have hn : (#(labelClass π (π i)):ℂ) ≠ 0 := by
    have := class_pos hπ (π i)
    positivity
  unfold D
  rw [Matrix.add_apply,quotient_apply,hg',hf,mul_comm _ (f i),mul_assoc,
    mul_inv_cancel₀ hn,mul_one,show f i=d i-C i i from rfl]
  abel

omit [Fintype J] [DecidableEq J] in
theorem invariant_diagonal (σ : Equiv.Perm I) {m : ℕ} (hm : 0<m)
    (hl : m<Fintype.card I) (d : I → ℂ) (hd : ∀ i, d (σ i)=d i)
    (ht : ∑ i, d i = (m:ℂ)) :
    ∃ C : Matrix I I ℂ, Stable σ C ∧ C*C=C ∧ ∀ i, C i i=d i := by
  by_cases h : ∀ i j, σ.SameCycle i j
  · exact single_cycle h hl.le d hd ht
  push Not at h
  obtain ⟨i,j,hij⟩ := h
  let π : I → Cycles σ := Quotient.mk _
  let := Fintype.ofFinite (Cycles σ)
  have hn : Nontrivial (Cycles σ) := ⟨π i,π j,fun h => hij (Quotient.exact h)⟩
  apply multiple_cycles (π:=π) Quotient.mk_surjective Fintype.one_lt_card
    _ _ hm hl d hd ht
  · intro i
    exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ i))
  exact fun i j h => Quotient.exact h


end CyclicProjection

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
