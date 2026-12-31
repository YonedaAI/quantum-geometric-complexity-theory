module

public import QGCT.Masking.QueryWitnessSpan

/-!
# Uniform one-sided alternatives up to input translation

Closing the forbidden class under translations gives an orbitwise
query problem. A detectable table increases the dimension of the
feature span when its entire orbit is adjoined, and conversely.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Witness

variable {n t : ℕ} {x : BooleanFunction n} {F G : Finset (BooleanFunction n)}
    {p : BooleanFunction n → ℂ}

def cloud (F : Finset (BooleanFunction n)) :=
  F.biUnion fun f => univ.image (translates f)

theorem mem_cloud : x ∈ cloud F ↔ ∃ f ∈ F, ∃ a, translates f a = x := by simp [cloud]

theorem cloud_mono (h : F ⊆ G) : cloud F ⊆ cloud G := by
  intro y hy
  obtain ⟨f,hf,ha⟩ := mem_cloud.mp hy
  exact mem_cloud.mpr ⟨f,h hf,ha⟩

theorem own_cloud (h : x ∈ F) : x ∈ cloud F :=
  mem_cloud.mpr ⟨x,h,origin n,by funext y; simp [translates,shift_comm (origin n)]⟩

theorem cloud_translation (h : x ∈ cloud F) (a : BitString n) : translates x a ∈ cloud F := by
  obtain ⟨f,hf,b,rfl⟩ := mem_cloud.mp h
  refine mem_cloud.mpr ⟨f,hf,shift b a,?_⟩
  funext y
  apply congrArg f
  funext i
  simp [shift]

theorem translate_expansion (hp : Expansion t p) (a : BitString n) :
    Expansion t (fun f => p (translates f a)) := by
  induction hp with
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | supported p S hs hh =>
    exact Expansion.supported _ (S.image (shift a)) (card_image_le.trans hs)
      (fun f g h => hh _ _ (fun i hi => h _ (mem_image_of_mem _ hi)))

theorem Possible.of_translate {a : BitString n} (h : Possible (cloud F) (translates x a) t) :
    Possible (cloud F) x t := by
  obtain ⟨p,hp,hx,hf⟩ := h.polynomial
  exact polynomial_possible (translate_expansion hp a)
    ⟨hx,fun y hy => hf _ (cloud_translation hy a)⟩

theorem Possible.out (h : Possible F x t) : x ∉ F :=
  fun hx => possible_iff_outside.mp h (member hx)

theorem possible_iff_strict :
    Possible (cloud F) x t ↔ space (cloud F) t < space (cloud (insert x F)) t := by
  rw [strict_iff (cloud_mono (subset_insert _ _))]
  refine ⟨fun h => ⟨x,own_cloud (mem_insert_self _ _),h⟩,?_⟩
  rintro ⟨f,hf,h⟩
  obtain ⟨g,hg,a,rfl⟩ := mem_cloud.mp hf
  rcases mem_insert.mp hg with rfl|hg
  · exact h.of_translate
  exact False.elim (h.out (mem_cloud.mpr ⟨g,hg,a,rfl⟩))

theorem possible_iff_dimension :
    Possible (cloud F) x t ↔
      Module.finrank ℂ (space (cloud F) t) < Module.finrank ℂ (space (cloud (insert x F)) t) := by
  rw [possible_iff_strict]
  refine ⟨Submodule.finrank_lt_finrank_of_lt,fun h => ?_⟩
  exact lt_of_le_not_ge (space_mono (cloud_mono (subset_insert _ _)))
    (fun h' => h.not_ge (Submodule.finrank_mono h'))

theorem dimension_pos (h : F.Nonempty) : 0 < Module.finrank ℂ (space (cloud F) t) := by
  obtain ⟨x,hx⟩ := h
  have hv : column t x ≠ 0 := by
    intro hv
    have hh := congrFun hv ⟨∅,by simp [masks]⟩
    simp [column,Fingerprint.character,QGCT.Langlands.Arithmetic.walsh] at hh
  let v : space (cloud F) t := ⟨column t x,member (own_cloud hx)⟩
  have : Nontrivial (space (cloud F) t) := ⟨⟨v,0,fun h' => hv (congrArg Subtype.val h')⟩⟩
  exact Module.finrank_pos

end Coherent.Witness

end QGCT.Masking
