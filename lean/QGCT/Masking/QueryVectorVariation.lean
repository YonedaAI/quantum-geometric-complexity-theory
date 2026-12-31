module

public import QGCT.Masking.QueryVectorUniformTransport

/-!
# A cheap permutation changes the number of varying wires by at most its cost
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
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

def vary (u : BitString n → BitString N) : Finset (Fin N) :=
  univ.filter fun i => ∃ x, u x i ≠ u (origin n) i

theorem coord_inj (F : BitString N → BitString N) (h : Function.Surjective F) :
    Function.Injective (fun i x => F x i) := by
  intro i j he
  obtain ⟨x,hx⟩ := h (fun l => decide (i=l))
  have hh : F x i = F x j := congrFun he x
  simpa [hx] using hh

theorem vary_le (F G : BitString N → BitString N) (u : BitString n → BitString N)
    (hF : Function.Surjective F) (hG : Function.Surjective G)
    (hc : (coordinates F ∪ coordinates G).ncard ≤ N+k) :
    #(vary (F ∘ u)) ≤ #(vary (G ∘ u)) + k := by
  let S := vary (F ∘ u)
  let T := (vary (G ∘ u))ᶜ
  let f := fun i x => F x i
  let g := fun i x => G x i
  have hd : _root_.Disjoint (S.image f) (T.image g) := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,he⟩ := mem_image.mp hz
    obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
    apply (mem_compl.mp hj)
    refine mem_filter.mpr ⟨mem_univ _,x,?_⟩
    change g j (u x) ≠ g j (u (origin n))
    rw [he]
    exact hx
  have ht : #(S.image f ∪ T.image g) ≤ (coordinates F ∪ coordinates G).ncard := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_mono
    intro y hy
    rcases mem_union.mp hy with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact Or.inl ⟨i,rfl⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact Or.inr ⟨j,rfl⟩
  rw [card_union_of_disjoint hd,card_image_of_injective _ (coord_inj F hF),
    card_image_of_injective _ (coord_inj G hG)] at ht
  have hh := card_add_card_compl (vary (G ∘ u))
  rw [Fintype.card_fin] at hh
  unfold T S at ht
  omega

def pack (a : I × Fin n ≃ Fin N) : R ≃ BitString N where
  toFun x j := x (a.symm j).1 (a.symm j).2
  invFun x i j := x (a (i,j))
  left_inv x := by funext i j;simp
  right_inv x := by funext j;simp

theorem perm_packed (a b : I × Fin n ≃ Fin N) (ρ : Equiv.Perm R) :
    packedPermutation a b ρ = pack b ∘ ρ ∘ (pack a).symm := rfl

theorem vary_packed (a b : I × Fin n ≃ Fin N) (ρ : Equiv.Perm R)
    (q : Mode) (hc : q.cost (coordinates (packedPermutation a b ρ)) ≤ k)
    (u v : BitString n → R) (hu : ∀ x, ρ (u x) = v x) :
    #(vary (pack b ∘ v)) ≤ #(vary (pack a ∘ u)) + k ∧
    #(vary (pack a ∘ u)) ≤ #(vary (pack b ∘ v)) + k := by
  let F := packedPermutation a b ρ
  have hf : Function.Surjective F :=
    (pack b).surjective.comp (ρ.surjective.comp (pack a).symm.surjective)
  have hh : (inputs N ∪ coordinates F).ncard ≤ N+k := by
    apply (Mode.prices.count _).trans
    apply Nat.add_le_add_left
    exact Nat.ceil_le.mpr ((maximum_inputs (Set.Subset.refl _)).trans
      ((q.price_le _).trans (Nat.cast_le.mpr hc)))
  change (coordinates (id : BitString N → BitString N) ∪ coordinates F).ncard ≤ _ at hh
  have he : F ∘ (pack a ∘ u) = pack b ∘ v := by funext x;simp [F,perm_packed,hu]
  rw [← he]
  exact ⟨vary_le F id _ hf Function.surjective_id (by rwa [Set.union_comm]),
    vary_le id F _ Function.surjective_id hf hh⟩

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
