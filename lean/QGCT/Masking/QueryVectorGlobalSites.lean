module

public import QGCT.Masking.QueryVectorAmplifiedTransport

/-!
# Sites affected anywhere under a one-site variation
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
theorem property_le (F G : BitString N → BitString N) (P : BooleanFunction N → Prop)
    (hF : Function.Surjective F) (hG : Function.Surjective G)
    (hc : (coordinates F ∪ coordinates G).ncard ≤ N+k) :
    #(univ.filter (fun i => P (fun x => F x i))) ≤
      #(univ.filter (fun i => P (fun x => G x i))) + k := by
  let S := univ.filter (fun i => P (fun x => F x i))
  let T := (univ.filter (fun i => P (fun x => G x i)))ᶜ
  let f := fun i x => F x i
  let g := fun i x => G x i
  have hd : _root_.Disjoint (S.image f) (T.image g) := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,he⟩ := mem_image.mp hz
    have hx : P (f i) := (mem_filter.mp hi).2
    apply mem_compl.mp hj
    exact mem_filter.mpr ⟨mem_univ _,show P (g j) from he.symm ▸ hx⟩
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
  have hh := card_add_card_compl (univ.filter (fun i => P (fun x => G x i)))
  rw [Fintype.card_fin] at hh
  unfold T S at ht
  omega

def variableBits (a : I × Fin n ≃ Fin N) (i : I) (ρ : Equiv.Perm R) :=
  univ.filter fun l => ∃ (u : R) (x : BitString n),
    pack a (ρ (line i u x)) l ≠ pack a (ρ u) l

theorem mem_bits {a : I × Fin n ≃ Fin N} {i : I} {ρ : Equiv.Perm R} {l : Fin N} :
    l ∈ variableBits a i ρ ↔ ∃ (u : R) (x : BitString n),
      pack a (ρ (line i u x)) l ≠ pack a (ρ u) l := by simp [variableBits]

theorem bit_price (a b : I × Fin n ≃ Fin N) (ρ : Equiv.Perm R)
    (q : Mode) (hc : q.cost (coordinates (packedPermutation a b ρ)) ≤ k)
    (i : I) (ω τ : Equiv.Perm R) (he : ∀ z, ρ (ω z) = τ z) :
    #(variableBits b i τ) ≤ #(variableBits a i ω) + k ∧
    #(variableBits a i ω) ≤ #(variableBits b i τ) + k := by
  let F := packedPermutation a b ρ
  have hf : Function.Surjective F :=
    (pack b).surjective.comp (ρ.surjective.comp (pack a).symm.surjective)
  have hh : (inputs N ∪ coordinates F).ncard ≤ N+k := by
    apply (Mode.prices.count _).trans
    apply Nat.add_le_add_left
    exact Nat.ceil_le.mpr ((maximum_inputs (Set.Subset.refl _)).trans
      ((q.price_le _).trans (Nat.cast_le.mpr hc)))
  change (coordinates (id : BitString N → BitString N) ∪ coordinates F).ncard ≤ _ at hh
  let P := fun f : BooleanFunction N => ∃ (u : R) (x : BitString n),
    f (pack a (ω (line i u x))) ≠ f (pack a (ω u))
  have h₁ : variableBits b i τ = univ.filter (fun l => P (fun x => F x l)) := by
    ext l
    simp [P,F,variableBits,perm_packed,he]
  have h₂ : variableBits a i ω = univ.filter
      (fun l => P (fun x => (id : BitString N → BitString N) x l)) := by
    ext l
    simp [P,variableBits]
  rw [h₁,h₂]
  exact ⟨property_le F id _ hf Function.surjective_id (by rwa [Set.union_comm]),
    property_le id F _ Function.surjective_id hf hh⟩

theorem id_bits (a : I × Fin n ≃ Fin N) (i : I) :
    #(variableBits a i 1) ≤ n := by
  let S := univ.image fun l => a (i,l)
  apply le_trans _ (show #S ≤ n by simpa using card_image_le (f:=fun l => a (i,l)) (s:=univ))
  apply card_le_card
  intro j hj
  obtain ⟨u,x,hx⟩ := (mem_filter.mp hj).2
  have he : (a.symm j).1 = i := by
    by_contra hn
    apply hx
    change line i u x (a.symm j).1 (a.symm j).2 = u (a.symm j).1 (a.symm j).2
    rw [line_off _ _ hn]
  exact mem_image.mpr ⟨(a.symm j).2,mem_univ _,by rw [← he];simp⟩

variable [Fintype I]

def sites (i : I) (ρ : Equiv.Perm R) :=
  univ.filter fun j => ∃ (u : R) (x : BitString n), ρ (line i u x) j ≠ ρ u j

theorem sites_le (a : I × Fin n ≃ Fin N) (i : I) (ρ : Equiv.Perm R) :
    #(sites i ρ) ≤ #(variableBits a i ρ) := by
  apply le_trans _ (card_image_le (s:=variableBits a i ρ) (f:=fun l => (a.symm l).1))
  apply card_le_card
  intro t ht
  obtain ⟨u,x,hx⟩ := (mem_filter.mp ht).2
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  refine mem_image.mpr ⟨a (t,j),mem_bits.mpr ⟨u,x,?_⟩,by simp⟩
  simpa [pack] using hj

theorem sites_price (a b : I × Fin n ≃ Fin N) (ρ : Equiv.Perm R)
    (q : Mode) (hc : q.cost (coordinates (packedPermutation a b ρ)) ≤ k)
    (i : I) : #(sites i ρ) ≤ n+k ∧ #(sites i ρ.symm) ≤ n+k := by
  have h₁ := (bit_price a b ρ q hc i 1 ρ (fun _ => rfl)).1
  have h₂ := (bit_price a b ρ q hc i ρ.symm 1 (fun z => ρ.apply_symm_apply z)).2
  exact ⟨(sites_le b i ρ).trans (h₁.trans (Nat.add_le_add_right (id_bits a i) _)),
    (sites_le a i ρ.symm).trans (h₂.trans (Nat.add_le_add_right (id_bits b i) _))⟩

theorem vary_in_sites (i : I) (ρ : Equiv.Perm R) (u : R) :
    varyingSites (ρ ∘ line i u) ⊆ sites i ρ := by
  intro t ht
  obtain ⟨x,hx⟩ := (mem_filter.mp ht).2
  by_contra hn
  apply hx
  have he (z : BitString n) : ρ (line i u z) t = ρ u t := by
    by_contra hy
    exact hn (mem_filter.mpr ⟨mem_univ _,u,z,hy⟩)
  exact (he x).trans (he (origin n)).symm

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
