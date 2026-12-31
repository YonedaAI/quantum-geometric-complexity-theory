module

public import QGCT.Quantum.PairedExtend

/-!
# Large injective lists give fresh address pairs
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Scope
open QGCT.Quantum.Bridge Equiv.Perm

variable {m k : ℕ} {J : Type} {D X : Finset (Fin m)} {p a b u w v q d : Fin m}
    {R : Finset (Arc m)} {L S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}
    {key : Fin (m*m) → Fin (m*m)} {z : BitString (m*m)}
    {A : Device D X p R S read}

open scoped Classical

open Equiv

structure Supply (L : Finset (Fin (m*m))) (key : Fin (m*m) → Fin (m*m)) (k : ℕ) :
    Prop where
  space : k ≤ m
  next : ∀ D : Finset (Fin m), D.card ≤ k →
    ∃ u w r l : Fin m, u ∉ D ∧ w ∉ D ∧ u ≠ w ∧ r ∉ D ∧ l ∉ D ∧ r ≠ l ∧
      edge u w ∈ L ∧ key (edge u w) = edge r l ∧ (r,l) ≠ (u,w)

theorem supply (hl : L ⊆ arcInputs m) (ht : ∀ i ∈ L, key i ∈ arcInputs m)
    (hi : Set.InjOn key ↑L) (hn : ∀ i ∈ L, key i ≠ i)
    (hb : 4*k*m < L.card) : Supply L key k := by
  have hu : L.card ≤ m*m := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have := lt_of_mul_lt_mul_right (hb.trans_le hu) (Nat.zero_le _)
  refine ⟨by omega,?_⟩
  intro D hd
  let B := (D ×ˢ univ ∪ univ ×ˢ D).image finProdFinEquiv
  have hc : B.card ≤ 2*D.card*m := by
    apply card_image_le.trans
    apply (card_union_le _ _).trans
    rw [card_product,card_product,card_univ,Fintype.card_fin]
    rw [two_mul,add_mul,mul_comm m]
  let T := L.filter fun i => key i ∈ B
  have hs : T.card ≤ B.card := card_le_card_of_injOn key (fun _ h => (mem_filter.mp h).2)
    (hi.mono (filter_subset _ _))
  have hh : 2*D.card*m < (L \ T).card := by
    have h₁ : L.card ≤ (L \ T).card + T.card := card_le_card_sdiff_add_card
    have h₂ := Nat.mul_le_mul_right m (show 2*D.card+2*D.card ≤ 4*k by omega)
    rw [add_mul] at h₂
    omega
  obtain ⟨u,w,h₁,h₂,ne,h⟩ := Access.fresh_arc (sdiff_subset.trans hl) hh
  obtain ⟨h,h'⟩ := mem_sdiff.mp h
  have hv : key (edge u w) ∉ B := fun e => h' (mem_filter.mpr ⟨h,e⟩)
  obtain ⟨⟨r,l⟩,hr,he⟩ := mem_image.mp (ht _ h)
  have eq : edge r l = key (edge u w) := he
  rw [← eq] at hv
  refine ⟨u,w,r,l,h₁,h₂,ne,?_,?_,(mem_activeArcs.mp hr).1,h,eq.symm,?_⟩
  · exact fun h => hv (mem_image_of_mem _ (mem_union_left _ (mem_product.mpr ⟨h,mem_univ l⟩)))
  · exact fun h => hv (mem_image_of_mem _ (mem_union_right _ (mem_product.mpr ⟨mem_univ r,h⟩)))
  exact fun e => hn _ h (eq.symm.trans (congrArg finProdFinEquiv e))

end QGCT.Quantum.Paired
