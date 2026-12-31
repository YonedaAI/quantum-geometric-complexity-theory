module

public import QGCT.Quantum.NonlinearAffineLaw

/-!
# Private translation witnesses for a minimal separating family
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

variable {I : Type} {P Q R : (I → Bool) → Bool}
    {x y z : I → Bool} {b c : Bool}

open scoped Classical


variable {S F R' : Finset ((I → Bool) → Bool)}

/-- Every position can be flipped without changing any other. -/
def Independent (S : Finset ((I → Bool) → Bool)) :=
  ∀ Q ∈ S, ∃ z, (∀ x, Q (shift x z) ≠ Q x) ∧
    ∀ P ∈ S, P ≠ Q → ∀ x, P (shift x z) = P x

def Separates (S F : Finset ((I → Bool) → Bool)) :=
  ∀ x y, (∀ P ∈ S, P x = P y) → ∀ P ∈ F, P x = P y

lemma Independent.subset (h : Independent S) (hs : R' ⊆ S) : Independent R' := by
  intro Q hq
  obtain ⟨z,he,hu⟩ := h _ (hs hq)
  exact ⟨z,he,fun P hp => hu P (hs hp)⟩

lemma private_pair (hs : Separates S F) (hn : ¬Separates (S.erase Q) F) :
    ∃ x y, Q x ≠ Q y ∧ ∀ P ∈ S, P ≠ Q → P x = P y := by
  unfold Separates at hn
  push Not at hn
  obtain ⟨x,y,he,P,hp,hne⟩ := hn
  refine ⟨x,y,?_,fun R hR en => he _ (mem_erase.mpr ⟨en,hR⟩)⟩
  intro e
  apply hne (hs x y _ P hp)
  intro R hR
  by_cases en : R = Q
  · exact en.symm ▸ e
  exact he _ (mem_erase.mpr ⟨en,hR⟩)

lemma basis (F : Finset ((I → Bool) → Bool)) (ha : ∀ Q ∈ F, Affine Q) :
    ∃ S ⊆ F, Independent S ∧ Separates S F := by
  let s := F.powerset.filter fun S => Separates S F
  have hF : F ∈ s := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fun _ _ h => h⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image s card ⟨F,hF⟩
  obtain ⟨hf,hs⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp hf
  refine ⟨S,sub,?_,hs⟩
  intro Q hq
  have hn : ¬Separates (S.erase Q) F := by
    intro e
    exact (card_erase_lt_of_mem hq).not_ge
      (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),e⟩))
  obtain ⟨x,y,e,hxy⟩ := private_pair hs hn
  exact ⟨shift x y,fun z => mt ((ha Q (sub hq)).translates x y z).mp e,
    fun P hp ne z => ((ha P (sub hp)).translates x y z).mpr (hxy P hp ne)⟩


end QGCT.Quantum.Nonlinear
