module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Label assignments across a hypergraph cut

Split an arbitrary dependent assignment into the labels seen on both
sides, the labels seen only on the left, and the remaining labels.
Unused labels are included in the last component, so the reindexing
preserves even the multiplicity from an isolated bond.
-/

@[expose] public section

open Finset

namespace QGCT.Quantum.TensorCut

variable {E : Type*} [Fintype E] [DecidableEq E] (D : E → Type*) (L R : Finset E)

abbrev Labels (S : Finset E) := (i : ↥S) → D i

def unpack (t : Labels D (L ∩ R)) (a : Labels D (L \ R)) (b : Labels D Lᶜ) :
    (i : E) → D i := fun i =>
  if h : i ∈ L then
    if k : i ∈ R then t ⟨i,mem_inter.mpr ⟨h,k⟩⟩ else a ⟨i,mem_sdiff.mpr ⟨h,k⟩⟩
  else b ⟨i,mem_compl.mpr h⟩

def labelSplit :
    ((i : E) → D i) ≃ Labels D (L ∩ R) × Labels D (L \ R) × Labels D Lᶜ where
  toFun f := (fun i => f i, fun i => f i, fun i => f i)
  invFun p := unpack D L R p.1 p.2.1 p.2.2
  left_inv f := by
    funext i
    simp only [unpack]
    split_ifs <;> rfl
  right_inv := by
    rintro ⟨t,a,b⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      simp [unpack,(mem_inter.mp i.property).1,(mem_inter.mp i.property).2]
    · funext i
      simp [unpack,(mem_sdiff.mp i.property).1,(mem_sdiff.mp i.property).2]
    funext i
    simp [unpack,mem_compl.mp i.property]

theorem unpack_left (t : Labels D (L ∩ R)) (a : Labels D (L \ R)) (b b' : Labels D Lᶜ)
    {i : E} (hi : i ∈ L) :
    unpack D L R t a b i = unpack D L R t a b' i := by simp [unpack,hi]

theorem unpack_right (t : Labels D (L ∩ R)) (a a' : Labels D (L \ R)) (b : Labels D Lᶜ)
    {i : E} (hi : i ∈ R) :
    unpack D L R t a b i = unpack D L R t a' b i := by
  by_cases h : i ∈ L <;> simp [unpack,h,hi]

omit [Fintype E] in
theorem labels_card [∀ e, Fintype (D e)] (S : Finset E) :
    Fintype.card (Labels D S) = ∏ i ∈ S, Fintype.card (D i) := by
  rw [Fintype.card_pi]
  exact (prod_subtype (p := fun i => i ∈ S) S (fun _ => Iff.rfl) (fun i => Fintype.card (D i))).symm

end QGCT.Quantum.TensorCut
