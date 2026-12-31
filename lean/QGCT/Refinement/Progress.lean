module

public import QGCT.Refinement.Cost

/-!
# Strictly increasing internal edges cannot carry an isolated signal
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

open QGCT.Transport
variable {I J B C : Type*} [Fintype I]

def Matched (F G : I → J) (W : Submodule ℂ (I → ℂ)) :=
  ∀ x ∈ W, ∀ b, Vanish F b x ↔ Vanish G b x

variable {F G : I → J} {W : Submodule ℂ (I → ℂ)}

omit [Fintype I] in
theorem Matched.reverse (h : Matched F G W) : Matched G F W :=
  fun x hx b => (h x hx b).symm

omit [Fintype I] in
theorem progress (h : Matched F G W) {x : I → ℂ} (hx : x ∈ W)
    {i : I} (hi : x i ≠ 0) : ∃ j, F j = G i ∧ x j ≠ 0 := by
  by_contra! hall
  exact hi ((h x hx _).mp hall i rfl)

/-- For a fixed coarse source vertex, only the edges to other coarse
vertices have been set to zero. The remaining ones point strictly
upwards among the fine labels. -/
theorem acyclic [LinearOrder C] (h : Matched F G W)
    (π : J → B) (w : J → C) {x : I → ℂ} (hx : x ∈ W)
    (hs : ∀ i, π (F i) = π (G i) → x i ≠ 0 → w (F i) < w (G i))
    (b : B) (hb : ∀ i, π (F i) = b → π (F i) ≠ π (G i) → x i=0) :
    Vanish (π ∘ F) b x := by
  intro j hj
  by_contra hne
  let A := univ.filter fun i => π (F i) = b ∧ x i ≠ 0
  obtain ⟨i,hi,hm⟩ := exists_max_image A (w ∘ F)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj,hne⟩⟩
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
  have he : π (F i) = π (G i) := Classical.byContradiction fun h' => h₂ (hb i h₁ h')
  obtain ⟨k,hk,hk'⟩ := progress h hx h₂
  have hh : k ∈ A :=
    mem_filter.mpr ⟨mem_univ _,by rw [hk, ← he,h₁],hk'⟩
  have hmax : w (F k) ≤ w (F i) := hm k hh
  rw [hk] at hmax
  exact (hs i he h₂).not_ge hmax

omit [Fintype I] in
theorem Matched.coarser (h : Matched F G W) (π : J → B) :
    Matched (π ∘ F) (π ∘ G) W := by
  have forward {f g : I → J} (k : Matched f g W) (x : I → ℂ) (hx : x ∈ W) (b : B)
      (hb : Vanish (π ∘ f) b x) : Vanish (π ∘ g) b x := by
    intro i hi
    by_contra hn
    obtain ⟨j,hj,hn'⟩ := progress k hx hn
    exact hn' (hb j (by simpa only [Function.comp_apply,hj] using hi))
  exact fun x hx b => ⟨forward h x hx b,forward h.reverse x hx b⟩
end QGCT.Refinement
