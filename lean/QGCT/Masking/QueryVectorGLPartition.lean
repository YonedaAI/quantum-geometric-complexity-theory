module

public import QGCT.Masking.QueryVectorGLRecolour

/-!
# Exact balanced block capacity with a prescribed size interval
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

variable [DecidableEq J]

theorem balanced (M : Type*) [Fintype M] [DecidableEq M]
    (hc : ∀ j, #(labelClass F j)≤Fintype.card M) :
    ∃ g : I → M, Proper F g ∧ ∀ a b, #(labelClass g a)≤#(labelClass g b)+1 := by
  have hh (j) : Nonempty (labelClass F j ↪ M) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc j)
  let e := fun j => Classical.choice (hh j)
  let g := fun x => e (F x) ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hp : Proper F g := by
    intro x y he hg
    let x' : labelClass F (F y) := ⟨x,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    have h : g x = e (F y) x' := by
      have ht (d) (hd : F x = d) :
          g x = e d ⟨x,mem_filter.mpr ⟨mem_univ _,hd⟩⟩ := by subst d;rfl
      exact ht _ he
    rw [h] at hg
    exact congrArg Subtype.val ((e (F y)).injective hg)
  obtain ⟨c,hc,hm⟩ := exists_min_image (univ.filter (Proper F : (I → M) → Prop))
    energy ⟨g,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  have hp := (mem_filter.mp hc).2
  refine ⟨c,hp,fun a b => ?_⟩
  by_contra! hh
  obtain ⟨x,hx,hy⟩ := hp.move (show #(labelClass c b)<#(labelClass c a) by omega)
  exact (energy_update hx hh).not_ge (hm _ (mem_filter.mpr ⟨mem_univ _,hp.update hy⟩))

theorem partition (M : Type*) [Fintype M] [DecidableEq M] {k : ℕ}
    (hc : ∀ j, #(labelClass F j)≤Fintype.card M)
    (hs : 2*Fintype.card M≤Fintype.card I) (ht : Fintype.card I≤k*Fintype.card M) :
    ∃ g : I → M, Partitioned F g ∧ ∀ a, #(labelClass g a)≤k := by
  obtain ⟨g,hg,hh⟩ := balanced M hc
  have he : ∑ a, #(labelClass g a)=Fintype.card I := by
    rw [← card_univ]
    exact (card_eq_sum_card_fiberwise (f:=g) (fun x _ => mem_univ (g x))).symm
  refine ⟨g,⟨hg,fun a => ?_⟩,fun a => ?_⟩
  · by_contra! h
    have hl : ∑ b, #(labelClass g b) < ∑ _b : M, (2:ℕ) :=
      sum_lt_sum (fun b _ => by have := hh b a;omega) ⟨a,mem_univ _,h⟩
    rw [he,sum_const,card_univ,smul_eq_mul,mul_comm] at hl
    exact hl.not_ge hs
  by_contra! h
  have hl : ∑ _b : M, k < ∑ b, #(labelClass g b) :=
    sum_lt_sum (fun b _ => by have := hh a b;omega) ⟨a,mem_univ _,h⟩
  rw [he,sum_const,card_univ,smul_eq_mul,mul_comm] at hl
  exact hl.not_ge ht


end BalancedBlocks

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
