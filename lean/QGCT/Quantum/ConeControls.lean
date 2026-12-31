module

public import QGCT.Quantum.ConeColor
import Mathlib.Tactic.Linarith

/-!
# How often a wire meets a relabeled selector

Randomize the vertex order jointly with the coloring. An individual
raw bit is a selector in at most 24/m of the orders. This counts only
off-diagonal selectors, so even the unused loops satisfy the same bound.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics
open QGCT.Quantum.Backbone

namespace QGCT.Quantum.Cone

variable {m q : ℕ}

abbrev Trial (m q : ℕ) := Sample (Perm (Fin m)) (m*m) q

def selector (q : ℕ) (i : Fin (m*m)) :=
  univ.filter fun x : Trial m q => i ∈ pull x.1 (controls m)

private lemma transitive {i j : Fin (m*m)} (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) :
    ∃ ρ : Perm (Fin m), relabel ρ j = i := by
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp hj
  obtain ⟨⟨p,q⟩,hp,rfl⟩ := mem_image.mp hi
  have hab : a ≠ b := (mem_activeArcs.mp ha).1
  have hpq : p ≠ q := (mem_activeArcs.mp hp).1
  let τ := swap a p
  have he : τ a = p := swap_apply_left _ _
  have hne : p ≠ τ b := fun h => hab (τ.injective (he.trans h))
  refine ⟨swap (τ b) q * τ,?_⟩
  rw [relabel_edge,Perm.mul_apply,Perm.mul_apply,he,swap_apply_of_ne_of_ne hne hpq,
    swap_apply_left]

lemma orbit_count (q : ℕ) (i : Fin (m*m)) :
    (selector q i).card * (arcInputs m).card ≤ Fintype.card (Trial m q) * (controls m).card := by
  by_cases hi : i ∈ arcInputs m
  swap
  · have hz : selector q i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
      have hs := controls_subset m (mem_pull.mp (mem_filter.mp hx).2)
      rw [relabel_edge] at hs
      obtain ⟨⟨p,r⟩,hp,he⟩ := mem_image.mp hs
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective he)
      exact hi (mem_image.mpr ⟨(a,b),mem_activeArcs.mpr
        ⟨fun e => (mem_activeArcs.mp hp).1 (congrArg x.1 e),mem_univ _⟩,rfl⟩)
    simp [hz]
  choose τ hτ using fun j : ↥(arcInputs m) => transitive hi j.property
  let f (x : Trial m q × ↥(arcInputs m)) : Trial m q × Fin (m*m) :=
    ((x.1.1 * τ x.2,x.1.2),relabel x.1.1 i)
  have hs (x : Trial m q × ↥(arcInputs m)) : relabel (f x).1.1 x.2.val = (f x).2 := by
    change relabel (x.1.1 * τ x.2) x.2.val = relabel x.1.1 i
    conv_rhs => rw [← hτ x.2]
    obtain ⟨⟨a,b⟩,he⟩ := finProdFinEquiv.surjective x.2.val
    rw [← he,relabel_edge,relabel_edge,relabel_edge]
    rfl
  have hinj : Function.Injective f := by
    intro x y he
    have hh := hs x
    rw [he] at hh
    have hxy : x.2 = y.2 := Subtype.ext ((relabel (f y).1.1).injective (hh.trans (hs y).symm))
    have hfst : x.1.1 * τ x.2 = y.1.1 * τ y.2 := congrArg (fun z => z.1.1) he
    rw [hxy] at hfst
    exact Prod.ext (Prod.ext (mul_right_cancel hfst) (congrArg (fun z => z.1.2) he)) hxy
  have hmap : Set.MapsTo f (↑(selector q i ×ˢ (univ : Finset ↥(arcInputs m))))
      (↑((univ : Finset (Trial m q)) ×ˢ controls m)) := fun _ hx =>
    mem_product.mpr ⟨mem_univ _,mem_pull.mp (mem_filter.mp (mem_product.mp hx).1).2⟩
  simpa only [card_product,card_univ,Fintype.card_coe] using
    card_le_card_of_injOn f hmap hinj.injOn

lemma selector_card (hm : 4 < m) (hq : q ≤ m) (i : Fin (m*m)) :
    (selector q i).card * q ≤ Fintype.card (Trial m q) * 24 := by
  have h := (orbit_count q i).trans (Nat.mul_le_mul_left _ (controls_card hm))
  rw [card_arcInputs,Nat.mul_left_comm _ m (m-1),← Nat.mul_assoc _ 12 m] at h
  have h' := Nat.le_of_mul_le_mul_left (show m*((selector q i).card*(m-1)) ≤
      m*(Fintype.card (Trial m q)*12) by linarith only [h]) (show 0 < m by omega)
  exact (Nat.mul_le_mul_left (selector q i).card (show q ≤ 2*(m-1) by omega)).trans
    (by linarith only [h'])

def queries (x : Trial m q) := pull x.1 (controls m) ∪ red x

lemma hits_card (hm : 4 < m) (hq : q ≤ m) (B : Finset (Fin (m*m))) :
    (univ.filter fun x : Trial m q => ¬Disjoint B (queries x)).card * q ≤
      Fintype.card (Trial m q) * (25 * B.card) := by
  let S (i : Fin (m*m)) := selector q i ∪ event (Perm (Fin m)) q i
  have hs : (univ.filter fun x : Trial m q => ¬Disjoint B (queries x)) ⊆ B.biUnion S := by
    intro x hx
    obtain ⟨i,hi,he⟩ := not_disjoint_iff.mp (mem_filter.mp hx).2
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    rcases mem_union.mp he with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have he (i : Fin (m*m)) (_ : i ∈ B) : (S i).card * q ≤ Fintype.card (Trial m q) * 25 := by
    have h₁ := selector_card hm hq i
    have h₂ : (event (Perm (Fin m)) q i).card * q ≤ Fintype.card (Trial m q) := event_card i
    apply (Nat.mul_le_mul_right q (card_union_le _ _)).trans
    rw [add_mul]
    omega
  apply (Nat.mul_le_mul_right q ((card_le_card hs).trans card_biUnion_le)).trans
  rw [sum_mul]
  apply (sum_le_sum he).trans
  rw [sum_const,smul_eq_mul,Nat.mul_comm B.card,Nat.mul_assoc]

end QGCT.Quantum.Cone
