module

public import QGCT.Refinement.Rotation

/-!
# An incremental dimension bound for equivariant linear codes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

open QGCT.Transport
variable {I J B C : Type*} [Fintype I]

variable {T : Type*} [Fintype T] [DecidableEq T] [DecidableEq B]
    {F G : I → J} {W : Submodule ℂ ((T → I) → ℂ)}

theorem coarsen (h : Matched (liftLabels T F) (liftLabels T G) W)
    (π : J → B) (w : J → ℤ) :
    ∃ U : Submodule ℂ ((T → I) → ℂ),
      Matched (liftLabels T (π ∘ F)) (liftLabels T (π ∘ G)) U ∧
      (∀ e, Preserved W e → Preserved U e) ∧
      finrank ℂ W + #(rises T π w F G) ≤ finrank ℂ U := by
  let E := loops (liftLabels T (π ∘ F)) (liftLabels T (π ∘ G))
  let D := rises T π w F G
  let A := E \ D
  have he (i) : i ∈ E ↔ liftLabels T π (liftLabels T F i) = liftLabels T π (liftLabels T G i) :=
    in_loops _ _ _
  have ht : ∀ i ∈ E, i ∉ A →
      total T w (liftLabels T F i) < total T w (liftLabels T G i) := by
    intro i hi ha
    have hd : i ∈ D := Classical.byContradiction fun h' => ha (mem_sdiff.mpr ⟨hi,h'⟩)
    exact (mem_filter.mp hd).2
  have hd : E \ A = D := Finset.sdiff_sdiff_eq_self (rises_subset T π w F G)
  refine ⟨(W ⊓ silent A) ⊔ silent Eᶜ,release_matched (π:=liftLabels T π) (A:=A) h (total T w) he ht,?_,?_⟩
  · intro e hw
    have hh : Fixed E e := loops_fixed (π ∘ F) (π ∘ G) e
    exact (hw.inf (hh.sdiff (rises_fixed F G π w e)).silent_ok).sup hh.compl.silent_ok
  · have hl := release_gain (π:=liftLabels T π) h (total T w) he (show A ⊆ E from sdiff_subset) ht
    rw [hd] at hl
    exact hl

/-- A binary refinement charges at least a quarter of the new tuple
disagreements. No assumption of equal marginal frequencies is required. -/
theorem increment [DecidableEq J] {π : J → B} {w : J → ℤ}
    (hs : BitSplit π w F G) (h : Matched (liftLabels T F) (liftLabels T G) W) :
    ∃ U : Submodule ℂ ((T → I) → ℂ),
      Matched (liftLabels T (π ∘ F)) (liftLabels T (π ∘ G)) U ∧
      (∀ e, Preserved W e → Preserved U e) ∧
      4 * finrank ℂ W + #(loops (π ∘ F) (π ∘ G))^Fintype.card T ≤
      4 * finrank ℂ U + #(loops F G)^Fintype.card T := by
  have hc := hs.count T
  obtain ⟨U,hu,hu',h₁⟩ := coarsen h π w
  obtain ⟨Z,hz,hz',h₂⟩ := coarsen h.reverse π w
  rcases le_total (finrank ℂ Z) (finrank ℂ U) with e|e
  · exact ⟨U,hu,hu',by omega⟩
  · exact ⟨Z,hz.reverse,hz',by omega⟩
end QGCT.Refinement
