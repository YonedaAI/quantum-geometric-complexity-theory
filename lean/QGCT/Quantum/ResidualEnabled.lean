module

public import QGCT.Quantum.ResidualProgram

/-!
# A common switch for the exceptional vertices

The core square may have to be assigned differently to satisfy a
test. Such a test disables the promise. When enabled, every selected
late address receives its full guard assignment.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open Equiv.Perm

variable {m k t : ℕ} {J : Type} {D X W B : Finset (Fin m)} {p a b u w v q d : Fin m}
    {R : Finset (Arc m)} {L S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}
    {U : Fin (m*m) → Finset (Fin m)} {z : BitString (m*m)}
    {A : Device D X p R S read}

open scoped Classical

open QGCT.Quantum.Shield QGCT.Quantum.Beacon Equiv

variable {i j l : Fin (m*m)} {M : Fin (m*m) → Finset (Fin (m*m))} {x y : BitString (m*m)}

def eligible (B : Finset (Fin m)) := arcInputs m ∩ internal Bᶜ

lemma eligible_sub (B : Finset (Fin m)) : eligible B ⊆ arcInputs m := inter_subset_left

lemma eligible_size (B : Finset (Fin m)) :
    m*(m-1) ≤ (eligible B).card + 2*B.card*m := by
  let V := (B ×ˢ univ ∪ univ ×ˢ B).image finProdFinEquiv
  have hv : V.card ≤ 2*B.card*m := by
    refine card_image_le.trans ((card_union_le _ _).trans ?_)
    rw [card_product,card_product,card_univ,Fintype.card_fin,two_mul,add_mul,mul_comm m]
  have hs : arcInputs m ⊆ eligible B ∪ V := by
    intro r hr
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective r
    by_cases ha : a ∈ B
    · exact mem_union_right _ (mem_image_of_mem _ (mem_union_left _ (mem_product.mpr ⟨ha,mem_univ b⟩)))
    by_cases hb : b ∈ B
    · exact mem_union_right _ (mem_image_of_mem _ (mem_union_right _ (mem_product.mpr ⟨mem_univ a,hb⟩)))
    exact mem_union_left _ (mem_inter.mpr ⟨hr,internal_iff.mpr ⟨mem_compl.mpr ha,mem_compl.mpr hb⟩⟩)
  rw [← card_arcInputs]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hv _))

lemma inside (hi : i ∈ eligible B) (hx : i ∈ internal (X ∪ B)) : i ∈ internal X := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨ha,hb⟩ := internal_iff.mp (mem_inter.mp hi).2
  obtain ⟨ha',hb'⟩ := internal_iff.mp hx
  exact internal_iff.mpr ⟨(mem_union.mp ha').resolve_right (mem_compl.mp ha),
    (mem_union.mp hb').resolve_right (mem_compl.mp hb)⟩

def Enabled (B : Finset (Fin m)) (L : Finset (Fin (m*m)))
    (M : Fin (m*m) → Finset (Fin (m*m))) (z x : BitString (m*m)) :=
  Fixed x z (internal B) →
    ∃ T ⊆ L, (∀ i ∈ T, Fixed x z (M i)) ∧
      ∀ i ∈ eligible B, Fixed x z (flags i) → Pivotal T x i

def plan (X B : Finset (Fin m)) (y z : BitString (m*m)) :=
  mix (internal (X ∪ B)) y z

namespace Secured

variable {A : Device univ X p ∅ S read}
    (h : Secured A B (fun i => vertices (M i)) (plan X B y z))

include h

lemma internal_value (s : J) (x : BitString (m*m)) (r) (hr : r ∈ internal (X ∪ B))
    (he : r ∈ internal X → x r = y r) : A.word s x r = y r := by
  by_cases ht : r ∈ internal X
  · exact (A.word_data _ _ _ ht).trans (he ht)
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨ha,hb⟩ := internal_iff.mp hr
  exact (h.outer _ ha _ hb (mt internal_iff.mpr ht) s x).trans (by simp [plan,mix,hr])

lemma controlled (s : J) (x : BitString (m*m)) (he : Fixed (A.word s x) z (internal B))
    (hi : i ∈ S) (hm : M i ⊆ arcInputs m) (hn : i ∉ M i) :
    Fixed (A.word s x) z (M i) := by
  intro r hr
  obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp (hm hr)
  subst r
  obtain ⟨ha,hb⟩ := incident hr
  have ht := h.guards i hi a ha b hb (mem_activeArcs.mp hab).1 (ne_of_mem_of_not_mem hr hn) s x
  by_cases hx : edge a b ∈ internal (X ∪ B)
  · obtain ⟨ha',hb'⟩ := internal_iff.mp hx
    exact he _ (internal_iff.mpr ⟨(mem_union.mp ha').resolve_left (disjoint_left.mp (h.away _ hi) ha),
      (mem_union.mp hb').resolve_left (disjoint_left.mp (h.away _ hi) hb)⟩)
  exact ht.trans (by simp [plan,mix,hx])

end Secured

end QGCT.Quantum.Residual
