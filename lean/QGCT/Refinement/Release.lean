module

public import QGCT.Refinement.Progress

/-!
# Releasing all old loops after restricting to an acyclic set
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

open QGCT.Transport
variable {I J B C : Type*} [Fintype I]

variable {F G : I → J} {W : Submodule ℂ (I → ℂ)} {π : J → B}
    {A E : Finset I} [LinearOrder C]

theorem extend_side (h : Matched F G W)
    (π : J → B) (w : J → C) {x y : I → ℂ} (hx : x ∈ W)
    (hs : ∀ i, π (F i) = π (G i) → x i ≠ 0 → w (F i) < w (G i))
    (hy : ∀ i, π (F i) ≠ π (G i) → y i = 0)
    (b : B) (hb : Vanish (π ∘ F) b (x+y)) : Vanish (π ∘ G) b (x+y) := by
  have hv : Vanish (π ∘ F) b x := by
    apply acyclic h π w hx hs b
    intro i hi he
    simpa only [Pi.add_apply,hy i he,add_zero] using hb i hi
  have hv' := (h.coarser π x hx b).mp hv
  intro i hi
  by_cases he : π (F i) = π (G i)
  · exact hb i (he.trans hi)
  · rw [Pi.add_apply,hy i he,add_zero,hv' i hi]

theorem release_matched [DecidableEq I] (h : Matched F G W) (w : J → C)
    (he : ∀ i, i ∈ E ↔ π (F i) = π (G i))
    (ha : ∀ i ∈ E, i ∉ A → w (F i) < w (G i)) :
    Matched (π ∘ F) (π ∘ G) ((W ⊓ silent A) ⊔ silent Eᶜ) := by
  intro z hz b
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  have hs : ∀ i, π (F i) = π (G i) → x i ≠ 0 → w (F i) < w (G i) :=
    fun i hi hn => ha i ((he i).mpr hi) (fun hd => hn (hx.2 i hd))
  have hn : ∀ i, π (F i) ≠ π (G i) → y i = 0 :=
    fun i hi => hy i (mem_compl.mpr (mt (he i).mp hi))
  exact ⟨extend_side h π w hx.1 hs hn b,
    extend_side h.reverse π (OrderDual.toDual ∘ w) hx.1
      (fun i hi hk => hs i hi.symm hk) (fun i hi => hn i (Ne.symm hi)) b⟩

theorem release_gain [DecidableEq I] (h : Matched F G W) (w : J → C)
    (he : ∀ i, i ∈ E ↔ π (F i) = π (G i)) (hs : A ⊆ E)
    (ha : ∀ i ∈ E, i ∉ A → w (F i) < w (G i)) :
    finrank ℂ W + #(E \ A) ≤
      finrank ℂ ((W ⊓ silent A) ⊔ silent Eᶜ : Submodule ℂ (I → ℂ)) := by
  apply release _ _ _ hs
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  have hu : ∀ i, π (F i) = π (G i) → x i ≠ 0 → w (F i) < w (G i) :=
    fun i hi hn => ha i ((he i).mpr hi) (fun hd => hn (hx.2 i hd))
  funext i
  exact acyclic h π w hx.1 hu (π (F i))
    (fun j _ hj => hy j (mem_compl.mpr (mt (he j).mp hj))) i rfl
end QGCT.Refinement
