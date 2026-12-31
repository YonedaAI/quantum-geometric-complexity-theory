module

public import QGCT.Masking.QueryVectorGLEndpoint

/-!
# Permutations inside all nonsingleton blocks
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

namespace BalancedBlocks

variable {M : Type*} [Fintype M] [DecidableEq M] {g : I → M} {a b : M} {x : I}

omit [Fintype M] [DecidableEq M] [DecidableEq I] in
theorem move_all (h : 2≤Fintype.card I) : ∃ σ : Equiv.Perm I, ∀ x, σ x≠x := by
  let e := Fintype.equivFin I
  let d := Fintype.card I
  have : NeZero d := ⟨by unfold d;omega⟩
  have hn : (1:Fin d)≠0 := by
    have hh : (1:Fin d).val=1 := by
      change 1 % d = 1
      rw [Nat.mod_eq_of_lt]
      unfold d;omega
    exact fun he => by rw [he] at hh;contradiction
  refine ⟨(e.trans (finRotate d)).trans e.symm,fun x he => ?_⟩
  have hh : finRotate d (e x)=e x := by
    simpa using congrArg e he
  rw [finRotate_apply] at hh
  exact hn (add_left_cancel (hh.trans (add_zero _).symm))

omit [Fintype M] [DecidableEq I] in
theorem map_blocks (hp : Partitioned F g) :
    ∃ σ : Equiv.Perm I, (∀ i, F (σ i)≠F i) ∧ ∀ i, g (σ i)=g i := by
  let T := fun a => {x // g x=a}
  have hh (a) : 2≤Fintype.card (T a) := by
    simpa [T,Fintype.card_subtype,labelClass] using hp.2 a
  choose τ hτ using fun a => move_all (hh a)
  let e := Equiv.sigmaFiberEquiv g
  let σ := (e.symm.trans (Equiv.sigmaCongrRight τ)).trans e
  have hs (i) : g (σ i)=g i := (τ (g i) ⟨i,rfl⟩).property
  refine ⟨σ,fun i he => ?_,hs⟩
  exact hτ (g i) ⟨i,rfl⟩ (Subtype.ext (hp.1 (σ i) i he (hs i)))

open CyclicProjection

theorem rank_blocks (hp : Partitioned F g) {σ : Equiv.Perm I} (hs : ∀ i, g (σ i)=g i) :
    Fintype.card M + (1-basisMap ℂ σ).rank ≤ Fintype.card I := by
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<#(labelClass g a) from lt_of_lt_of_le (by decide) (hp.2 a))
    exact ⟨x,(mem_filter.mp hx).2⟩
  have hr : Fintype.card M ≤ (basisMap ℂ g).rank := by
    have hr := Matrix.rank_mul_le_right (average g) (inclusion g)
    rwa [average_inclusion hg,Matrix.rank_one,inclusion,Matrix.rank_transpose] at hr
  apply le_trans (Nat.add_le_add_right hr _)
  apply Matrix.rank_add_rank_le_card_of_mul_eq_zero
  rw [Matrix.mul_sub,Matrix.mul_one,basisMap_mul,show g ∘ σ=g from funext hs,sub_self]


end BalancedBlocks

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
