module

public import QGCT.Quantum.RoutingRows

/-!
# One outside assignment for every filling of the prescribed coordinates

The projection distinguishes graphs with a spanning cycle from graphs
without any supported permutation. All unrelated bits in the data set
remain free, including all other bits in the addressed row.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing

open QGCT.Quantum.Switch
open Cslib.ForMathlib.Equiv.Perm (matrixBits matrixBits_finProdFinEquiv)

variable {m : ℕ} {R S : Finset (Fin (m*m))} {a b p q : Fin m} {e : Fin (m*m)}
  {x y z : BitString (m*m)}

/-- The directed adjacency relation supports a permutation. Fixed
points are allowed, so a negative instance excludes even loop covers. -/
def Covered (x : BitString (m*m)) : Prop :=
  ∃ ρ : Perm (Fin m), ∀ v, x (edge v (ρ v)) = true

structure Separates (f : BooleanFunction (m*m)) : Prop where
  cycle : ∀ x, directedHamiltonian m x = true → f x = true
  cover : ∀ x, f x = true → Covered x

lemma separates (m) : Separates (directedHamiltonian m) where
  cycle := fun _ h => h
  cover := fun _ h => by
    obtain ⟨ρ,_,he⟩ := directedHamiltonian_iff.mp h
    exact ⟨ρ,he⟩

/-- One program for an entire interval of graph predicates. -/
structure Address (S : Finset (Fin (m*m))) (e : Fin (m*m)) (π : Perm (Fin m)) : Prop where
  tour : π.IsCycleOn Set.univ
  agrees : ∀ x, x e = true → directedHamiltonian m (mix S x (matrixBits π)) = true
  necessary : ∀ x, Covered (mix S x (matrixBits π)) → x e = true

lemma Address.read {π : Perm (Fin m)} (h : Address S e π)
    {f : BooleanFunction (m*m)} (hf : Separates f) (x : BitString (m*m)) :
    f (mix S x (matrixBits π)) = x e :=
  Bool.eq_iff_iff.mpr ⟨fun he => h.necessary _ (hf.cover _ he),fun he =>
    hf.cycle _ (h.agrees x he)⟩

theorem address (ne : a ≠ b) (hS : edge a b ∈ S) (hb : Sufficient (S.erase (edge a b)) a) :
    ∃ π, Address S (edge a b) π := by
  let R := S.erase (edge a b)
  obtain ⟨π,hπ,hv,hf⟩ := prescribed (D:=rows R a) (F:=blocked R a) ne
    (by simp) (by rw [Fintype.card_fin]; exact hb)
  refine ⟨π,hπ,?_,?_⟩
  · intro x hx
    refine directedHamiltonian_iff.mpr ⟨π,hπ,fun p => ?_⟩
    by_cases hp : p = a
    · subst p; simp [mix,hv,hS,hx]
    have he : edge p (π p) ∉ S := by
      intro h
      have ht : π p ∈ heads R p := mem_heads.mpr (mem_erase.mpr ⟨by simp [edge,hp],h⟩)
      exact hf p (mem_rows.mpr ⟨hp,_,ht⟩) (mem_union_right _ ht)
    simp [mix,he,matrixBits_finProdFinEquiv]
  rintro x ⟨ρ,hρ⟩
  by_cases ht : ρ a = b
  · simpa [mix,hS,ht] using hρ a
  exfalso
  have move (p) (hp : π p ≠ ρ p) : ρ p ∈ heads R p := by
    have hne : edge p (ρ p) ≠ edge a b := by
      intro h
      obtain ⟨rfl,hh⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
      exact ht hh
    refine mem_heads.mpr (mem_erase.mpr ⟨hne,?_⟩)
    by_contra hm
    have hh := hρ p
    rw [mix,ite_eq_right hm] at hh
    simp [edge,matrixBits_finProdFinEquiv,hp] at hh
  have he : π a ≠ ρ a := fun h => ht (h.symm.trans hv)
  obtain ⟨p,hp⟩ := π.surjective (ρ a)
  have ne' : p ≠ a := fun h => he (h ▸ hp)
  have hh := move p (fun h => ne' (ρ.injective (h.symm.trans hp)))
  exact hf p (mem_rows.mpr ⟨ne',_,hh⟩) (mem_union_left _ (hp.symm ▸ move a he))

theorem full (hc : S.card + 2 ≤ m) (he : e ∈ S) (hi : e ∈ arcInputs m) :
    ∃ π, Address S e π := by
  obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hi
  apply address (mem_activeArcs.mp h).1 he
  apply sufficient_card
  rw [card_erase_of_mem he]
  have := card_pos.mpr (show S.Nonempty from ⟨_,he⟩)
  omega

end QGCT.Quantum.Routing
