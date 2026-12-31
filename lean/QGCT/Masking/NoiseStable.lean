module

public import QGCT.Masking.NoiseGrowth

/-!
# A bounded tuple witnessing stability of all finer supports

Maximize the number of nonzero discrepancies minus the number of
positions, breaking ties in favor of larger tuples. The first support
gain lemma rules out every subsequent gain within the budget.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    {R P : I → X → Bool} {S T : Finset X} {d r : ℕ}

def Stable (R P : I → X → Bool) (S : Finset X) (d : ℕ) : Prop :=
  ∀ T, S ⊆ T → #T ≤ d → #(supp R P S) = #(supp R P T)

def Sparse (R P : I → X → Bool) (d r : ℕ) : Prop :=
  ∀ T, #T ≤ d → #(supp R P T) ≤ r

theorem first_growth (h : S ⊆ T) (hlt : #(supp R P S) < #(supp R P T)) :
    ∃ V, S ⊆ V ∧ V ⊆ T ∧ #(supp R P S) < #(supp R P V) ∧ First R P S V := by
  let B := T.powerset.filter fun U => S ⊆ U ∧ #(supp R P S) < #(supp R P U)
  have hb : T ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h,hlt⟩
  obtain ⟨V,hv,hm⟩ := exists_min_image B card ⟨T,hb⟩
  obtain ⟨hvt,hsv,hl⟩ := mem_filter.mp hv
  refine ⟨V,hsv,mem_powerset.mp hvt,hl,fun U hsu huv => ?_⟩
  apply (supp_mono hsu).antisymm
  by_contra! hn
  exact (card_lt_card huv).not_ge (hm U (mem_filter.mpr ⟨mem_powerset.mpr
    (huv.1.trans (mem_powerset.mp hvt)),hsu,hn⟩))

theorem exists_stable (hs : Sparse R P d r) :
    ∃ S, #S ≤ r ∧ #S ≤ d ∧ Stable R P S d := by
  let B := univ.filter fun S : Finset X => #S ≤ d
  let m := fun S => (#(supp R P S) : ℤ) - #S
  have hb : ∅ ∈ B := by simp [B]
  obtain ⟨A,ha,hm⟩ := exists_max_image B m ⟨∅,hb⟩
  have he : A ∈ B.filter fun W => m A ≤ m W := mem_filter.mpr ⟨ha,le_rfl⟩
  obtain ⟨S,hS,hc⟩ := exists_max_image _ card ⟨A,he⟩
  obtain ⟨hsb,has⟩ := mem_filter.mp hS
  have hsd := (mem_filter.mp hsb).2
  have hsr := hs S hsd
  have h0 := (hm _ hb).trans has
  have hle : #S ≤ #(supp R P S) := by
    simp only [m,card_empty] at h0
    omega
  refine ⟨S,hle.trans hsr,hsd,fun T hst ht => ?_⟩
  apply (supp_mono hst).antisymm
  by_contra! hn
  obtain ⟨V,hsv,hvt,hl,hf⟩ := first_growth hst hn
  have hg := hf.gain hsv hl
  apply (lt_of_le_of_ne (card_le_card hsv) (fun hq => ?_)).not_ge
    (hc V (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(card_le_card hvt).trans ht⟩,?_⟩))
  · apply has.trans
    have hh := card_sdiff_add_card_eq_card hsv
    dsimp only [m]
    omega
  have hh := eq_of_subset_of_card_le hsv hq.ge
  exact hl.ne (congrArg (fun U => #(supp R P U)) hh)

theorem Stable.extends (hs : Stable R P S d) (h : S ⊆ T) (ht : #T ≤ d) :
    Stable R P T d := by
  intro V hv hd
  exact (hs T h ht).symm.trans (hs V (h.trans hv) hd)

theorem Stable.zero (hs : Stable R P S d) (h : S ⊆ T) (ht : #T ≤ d)
    {u : X → Bool} (hu : mass R P S (clip S u) = 0) : mass R P T u = 0 := by
  by_contra hn
  exact mem_supp.mp (clip_mem h (hs T h ht) (mem_supp.mpr hn)) hu

end Noise

end QGCT.Masking
