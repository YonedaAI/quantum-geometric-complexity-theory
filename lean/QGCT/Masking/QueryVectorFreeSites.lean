module

public import QGCT.Masking.QueryVectorReadEvents

/-!
# All but the paid slots give events that read every bit at most twice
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

def deps (a b : I × Fin n ≃ Fin N) (F : BitString N → BitString N) (i : I) :=
  univ.filter fun l => (∃ j, a (i,j) = l) ∨ (∃ j, ∀ x, F x (b (i,j)) = x l)

variable [Fintype I]

def free (b : I × Fin n ≃ Fin N) (F : BitString N → BitString N) :=
  univ.filter fun i => ∀ j, (fun x => F x (b (i,j))) ∈ inputs N

def badWire (f : BooleanFunction N) := f ∉ inputs N

theorem free_cost (b : I × Fin n ≃ Fin N) (F : BitString N → BitString N)
    (hF : Function.Surjective F) (q : Mode) (hc : q.cost (coordinates F) ≤ k) :
    Fintype.card I - k ≤ #(free b F) := by
  have hh : (inputs N ∪ coordinates F).ncard ≤ N+k := by
    apply (Mode.prices.count _).trans
    apply Nat.add_le_add_left
    exact Nat.ceil_le.mpr ((maximum_inputs (Set.Subset.refl _)).trans
      ((q.price_le _).trans (Nat.cast_le.mpr hc)))
  let P := badWire (N:=N)
  have ht := property_le F id P hF Function.surjective_id (k:=k)
    (by rw [Set.union_comm];exact hh)
  have he : (univ.filter (fun i => P (fun x => (id : BitString N → BitString N) x i))) = ∅ :=
    eq_empty_of_forall_notMem fun i hi => (mem_filter.mp hi).2 ⟨i,rfl⟩
  rw [he,card_empty,zero_add] at ht
  let L := univ.filter fun i => P (fun x => F x i)
  have hs : #(free b F)ᶜ ≤ k := by
    apply le_trans _ (show #L ≤ k from ht)
    apply le_trans _ (card_image_le (s:=L) (f:=fun l => (b.symm l).1))
    apply card_le_card
    intro i hi
    have hn : ¬∀ j, (fun x => F x (b (i,j))) ∈ inputs N :=
      fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨j,hj⟩ := not_forall.mp hn
    exact mem_image.mpr ⟨b (i,j),mem_filter.mpr ⟨mem_univ _,hj⟩,by simp⟩
  have ha := card_add_card_compl (free b F)
  omega

theorem deps_count (a b : I × Fin n ≃ Fin N) (F : BitString N → BitString N)
    (hF : Function.Surjective F) (l : Fin N) :
    #{i∈free b F | l ∈ deps a b F i} ≤ 2 := by
  let S := univ.filter fun i => ∃ j, a (i,j) = l
  let T := univ.filter fun i => ∃ j, ∀ x, F x (b (i,j)) = x l
  have hs : #S ≤ 1 := by
    apply card_le_one.mpr
    intro i hi t ht
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    obtain ⟨u,hu⟩ := (mem_filter.mp ht).2
    exact congrArg Prod.fst (a.injective (hj.trans hu.symm))
  have ht : #T ≤ 1 := by
    apply card_le_one.mpr
    intro i hi t ht
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    obtain ⟨u,hu⟩ := (mem_filter.mp ht).2
    have he : b (i,j) = b (t,u) := coord_inj F hF (funext fun x => (hj x).trans (hu x).symm)
    exact congrArg Prod.fst (b.injective he)
  apply le_trans _ ((card_union_le ..).trans (Nat.add_le_add hs ht))
  apply card_le_card
  intro i hi
  rcases (mem_filter.mp (mem_filter.mp hi).2).2 with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem free_agree (a b : I × Fin n ≃ Fin N) (F : BitString N → BitString N)
    {i : I} (hi : i∈free b F) (x y : BitString N) (h : ∀ l∈deps a b F i, x l = y l) :
    (pack a).symm x i = (pack a).symm y i ∧
      (pack b).symm (F x) i = (pack b).symm (F y) i := by
  constructor
  · funext j
    exact h (a (i,j)) (mem_filter.mpr ⟨mem_univ _,Or.inl ⟨j,rfl⟩⟩)
  funext j
  obtain ⟨l,hl⟩ := (mem_filter.mp hi).2 j
  have he (z) : F z (b (i,j)) = z l := congrFun hl.symm z
  exact (he x).trans ((h l (mem_filter.mpr ⟨mem_univ _,Or.inr ⟨j,he⟩⟩)).trans (he y).symm)

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
