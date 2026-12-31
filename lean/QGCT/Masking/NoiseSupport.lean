module

public import QGCT.Masking.ProbePatterns

/-!
# Support of signed row counts under restriction

Patterns are padded by false outside the selected positions. A coarser
support is contained in the projected finer support. Equality of the two
cardinalities therefore makes the projection bijective on the support.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Positions.Stencil

namespace Noise

variable {I X : Type*} [Fintype I] [DecidableEq X]

def clip (S : Finset X) (u : X → Bool) (x : X) : Bool :=
  if x ∈ S then u x else false

@[simp] theorem clip_apply {S : Finset X} (u : X → Bool) {x : X} (hx : x ∈ S) :
    clip S u x = u x := ite_eq_left hx

@[simp] theorem clip_clip {S T : Finset X} (h : S ⊆ T) (u : X → Bool) :
    clip S (clip T u) = clip S u := by
  funext x
  by_cases hx : x ∈ S
  · rw [clip_apply _ hx,clip_apply _ hx,clip_apply _ (h hx)]
  simp [clip,hx]

def sample (R : I → X → Bool) (S : Finset X) (i : I) := clip S (R i)

variable [Fintype X]

def mass (R P : I → X → Bool) (S : Finset X) := gap (sample R S) (sample P S)

def supp (R P : I → X → Bool) (S : Finset X) :=
  discrepancies (sample R S) (sample P S)

variable {R P : I → X → Bool} {S T : Finset X} {u v : X → Bool}

@[simp] theorem mem_supp : u ∈ supp R P S ↔ mass R P S u ≠ 0 := by
  simp [supp,mass,discrepancies]

theorem clip_fixed (hu : u ∈ supp R P S) : clip S u = u := by
  rcases mem_union.mp (discrepancy_subset _ _ hu) with hr|hr
  all_goals
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact clip_clip (Subset.refl S) _

theorem exists_diff (hu : u ∈ supp R P T) (hv : v ∈ supp R P T) (hne : u ≠ v) :
    ∃ x ∈ T, u x ≠ v x := by
  by_contra! h
  apply hne
  rw [← clip_fixed hu,← clip_fixed hv]
  funext x
  simp only [clip]
  split
  · exact h x ‹_›
  rfl

omit [DecidableEq X] in
theorem sum_count (R : I → X → Bool) (u : X → Bool) :
    (∑ i, if R i = u then (1:ℤ) else 0) = count R u := by
  rw [← sum_filter]
  simp [count]

theorem mass_project (h : S ⊆ T) (R P : I → X → Bool) (u : X → Bool) :
    mass R P S u = ∑ v ∈ supp R P T, if clip S v = u then mass R P T v else 0 := by
  have he := difference_sum (sample R T) (sample P T) (fun v => if clip S v = u then 1 else 0)
  have hh (Q : I → X → Bool) (i : I) : clip S (sample Q T i) = sample Q S i :=
    clip_clip h _
  simp only [hh,sum_count,mul_ite,mul_one,mul_zero] at he
  exact he

theorem supp_subset (h : S ⊆ T) : supp R P S ⊆ (supp R P T).image (clip S) := by
  intro u hu
  by_contra hn
  apply mem_supp.mp hu
  rw [mass_project h]
  exact sum_eq_zero fun v hv => ite_eq_right fun he => hn (mem_image.mpr ⟨v,hv,he⟩)

theorem supp_mono (h : S ⊆ T) : #(supp R P S) ≤ #(supp R P T) :=
  (card_le_card (supp_subset h)).trans card_image_le

theorem image_supp (h : S ⊆ T) (he : #(supp R P S) = #(supp R P T)) :
    (supp R P T).image (clip S) = supp R P S :=
  (eq_of_subset_of_card_le (supp_subset h) (card_image_le.trans he.ge)).symm

theorem clip_mem (h : S ⊆ T) (he : #(supp R P S) = #(supp R P T))
    (hu : u ∈ supp R P T) : clip S u ∈ supp R P S := by
  rw [← image_supp h he]
  exact mem_image_of_mem _ hu

theorem clip_inj (h : S ⊆ T) (he : #(supp R P S) = #(supp R P T)) :
    Set.InjOn (clip S) ↑(supp R P T) :=
  card_image_iff.mp (by rw [image_supp h he,he])

theorem neighbor (h : S ⊆ T) (hu : u ∈ supp R P T) (hn : clip S u ∉ supp R P S) :
    ∃ v ∈ supp R P T, v ≠ u ∧ clip S v = clip S u := by
  by_contra! he
  rw [mem_supp,not_not,mass_project h] at hn
  rw [sum_eq_single_of_mem u hu (fun v hv hvu => ite_eq_right (he v hv hvu)), ite_eq_left rfl] at hn
  exact mem_supp.mp hu hn

theorem split_of_growth (h : S ⊆ T) (hlt : #(supp R P S) < #(supp R P T)) :
    ∃ u ∈ supp R P T, ∃ v ∈ supp R P T, v ≠ u ∧ clip S v = clip S u := by
  by_contra! hn
  have hi : Set.InjOn (clip S) ↑(supp R P T) := by
    intro u hu v hv huv
    exact of_not_not fun hne => hn v hv u hu hne huv
  have hh : (supp R P T).image (clip S) ⊆ supp R P S := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    by_contra he
    obtain ⟨v,hv,hne,hv'⟩ := neighbor h hu he
    exact hn u hu v hv hne hv'
  exact hlt.not_ge ((card_image_iff.mpr hi).symm.le.trans (card_le_card hh))

end Noise

end QGCT.Masking
