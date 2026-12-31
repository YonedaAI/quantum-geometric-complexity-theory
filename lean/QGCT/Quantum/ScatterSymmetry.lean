module

public import QGCT.Quantum.PanelBarrier
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Powerset

/-!
# Uniform images of a set under a random permutation
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv

namespace QGCT.Quantum.Scatter

variable {U : Type} [Fintype U] [DecidableEq U] {S T X Y : Finset U}

lemma transport (h : X.card = Y.card) :
    ∃ π : Perm U, X.image π = Y := by
  have hc : Fintype.card ↥X = Fintype.card ↥Y := by simpa using h
  let a : ↥X ≃ ↥Y := Fintype.equivOfCardEq hc
  let b : {x : U // x ∉ X} ≃ {x : U // x ∉ Y} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,hc])
  let π := (sumCompl (· ∈ X)).symm.trans ((sumCongr a b).trans (sumCompl (· ∈ Y)))
  have eq (x) (hx : x ∈ X) : π x = a ⟨x,hx⟩ := by
    simp [π,sumCompl_symm_apply_of_pos hx]
  refine ⟨π,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rw [eq x hx]
    exact (a _).property
  intro hy
  obtain ⟨x,hx⟩ := a.surjective ⟨y,hy⟩
  exact mem_image.mpr ⟨x.val,x.property,(eq x _).trans (congrArg Subtype.val hx)⟩

def fiber (T X : Finset U) := univ.filter (fun π : Perm U => T.image π = X)

lemma fiber_uniform (T : Finset U) (h : X.card = Y.card) :
    (fiber T X).card = (fiber T Y).card := by
  obtain ⟨π,rfl⟩ := transport h
  have he : fiber T (X.image π) = (fiber T X).image (fun σ => σ.trans π) := by
    ext σ
    constructor
    · intro hs
      refine mem_image.mpr ⟨σ.trans π.symm,mem_filter.mpr ⟨mem_univ _,?_⟩,Equiv.ext fun i => π.apply_symm_apply (σ i)⟩
      change T.image (π.symm ∘ σ) = X
      rw [← image_image,(mem_filter.mp hs).2,image_image]
      simp only [Function.comp_def,π.symm_apply_apply,image_id']
    intro hs
    obtain ⟨ρ,hr,rfl⟩ := mem_image.mp hs
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change T.image (π ∘ ρ) = X.image π
    rw [← image_image,(mem_filter.mp hr).2]
  rw [he,card_image_of_injective]
  intro σ τ e
  exact Equiv.ext fun i => π.injective (congrArg (fun f : Perm U => f i) e)

def inside (T S : Finset U) := univ.filter (fun π : Perm U => T.image π ⊆ S)

theorem uniform (T S : Finset U) :
    (inside T S).card = S.card.choose T.card * (fiber T T).card := by
  have eq : inside T S = (S.powersetCard T.card).biUnion (fiber T) := by
    ext σ
    simp only [inside,fiber,mem_biUnion,mem_filter,mem_univ,true_and,mem_powersetCard]
    simp [card_image_of_injective T σ.injective]
  have hd : Set.PairwiseDisjoint (↑(S.powersetCard T.card)) (fiber T) := by
    intro A _ B _ ne
    apply disjoint_left.mpr
    exact fun _ ha hb => ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  rw [eq,card_biUnion hd]
  calc
    _ = ∑ _ ∈ S.powersetCard T.card, (fiber T T).card :=
      sum_congr rfl fun _ hx => fiber_uniform T (mem_powersetCard.mp hx).2
    _ = _ := by simp

theorem uniform_mul (T S : Finset U) :
    (inside T S).card * (Fintype.card U).choose T.card =
      Fintype.card (Perm U) * S.card.choose T.card := by
  have he := uniform T univ
  simp [inside] at he
  rw [uniform,he]
  ac_rfl

end QGCT.Quantum.Scatter
