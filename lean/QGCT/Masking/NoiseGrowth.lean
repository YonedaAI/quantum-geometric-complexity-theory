module

public import QGCT.Masking.NoiseSupport

/-!
# The support gain pays for all coordinates in a minimal witness

If the first increase of the number of nonzero discrepancies needs
at least two extra positions, some finer atom vanishes after deleting
any one new position. Its distinct neighbors give the required gain.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    {R P : I → X → Bool} {S T : Finset X} {u v : X → Bool} {x y : X}

def First (R P : I → X → Bool) (S T : Finset X) : Prop :=
  ∀ U, S ⊆ U → U ⊂ T → #(supp R P S) = #(supp R P U)

omit [Fintype X] in
theorem le_drop (h : S ⊆ T) (hx : x ∈ T \ S) : S ⊆ T.erase x := by
  exact subset_erase.mpr ⟨h,(mem_sdiff.mp hx).2⟩

omit [Fintype X] in
theorem ins_drop (h : S ⊆ T) (hx : x ∈ T \ S) (hy : y ∈ T \ S)
    (hne : x ≠ y) : insert x S ⊆ T.erase y :=
  insert_subset (mem_erase.mpr ⟨hne,(mem_sdiff.mp hx).1⟩) (le_drop h hy)

theorem First.drop (hf : First R P S T) (h : S ⊆ T) (hx : x ∈ T \ S) :
    #(supp R P S) = #(supp R P (T.erase x)) :=
  hf _ (le_drop h hx) (erase_ssubset (mem_sdiff.mp hx).1)

theorem First.ins (hf : First R P S T) (h : S ⊆ T) (hx : x ∈ T \ S)
    (hy : y ∈ T \ S) (hne : x ≠ y) :
    #(supp R P S) = #(supp R P (insert x S)) :=
  hf _ (subset_insert _ _) (Finset.ssubset_of_subset_of_ssubset (ins_drop h hx hy hne)
    (erase_ssubset (mem_sdiff.mp hy).1))

theorem First.missing (hf : First R P S T) (h : S ⊆ T) (hx : x ∈ T \ S)
    (hy : y ∈ T \ S) (hne : x ≠ y) (hn : clip (insert x S) u ∉ supp R P (insert x S)) :
    clip (T.erase y) u ∉ supp R P (T.erase y) := by
  intro hu
  have hh := ins_drop h hx hy hne
  have he := clip_mem hh ((hf.ins h hx hy hne).symm.trans (hf.drop h hy)) hu
  exact hn ((clip_clip hh u) ▸ he)

theorem differs_at (hu : u ∈ supp R P T) (hv : v ∈ supp R P T) (hne : v ≠ u)
    (he : clip (T.erase x) v = clip (T.erase x) u) : v x ≠ u x := by
  obtain ⟨y,hy,hd⟩ := exists_diff hv hu hne
  by_cases hyx : y = x
  · exact hyx ▸ hd
  have hm := mem_erase.mpr ⟨hyx,hy⟩
  exact (hd (by simpa only [clip_apply _ hm] using congrFun he y)).elim

theorem First.silent (hf : First R P S T) (h : S ⊆ T) (hx : x ∈ T \ S)
    (hy : y ∈ T \ S) (hne : x ≠ y) (hu : u ∈ supp R P T)
    (hn : clip (insert x S) u ∉ supp R P (insert x S)) :
    ∃ w ∈ supp R P T, ∀ z ∈ T \ S, clip (T.erase z) w ∉ supp R P (T.erase z) := by
  by_cases hh : clip (T.erase x) u ∈ supp R P (T.erase x)
  · obtain ⟨v,hv,hvu,he⟩ := neighbor (erase_subset _ _) hu (hf.missing h hx hy hne hn)
    have eq₁ : clip (insert x S) v = clip (insert x S) u := by
      have hh' := ins_drop h hx hy hne
      rw [← clip_clip hh' v,he,clip_clip hh']
    refine ⟨v,hv,fun z hz => ?_⟩
    by_cases hxz : x = z
    · subst z
      intro hh'
      have he' := le_drop h hx
      have hi := clip_inj he' (hf.drop h hx) hh' hh (by
        rw [clip_clip he',clip_clip he',← clip_clip (subset_insert x S) v,eq₁,clip_clip
          (subset_insert x S)])
      have hm := mem_erase.mpr ⟨hne.symm,(mem_sdiff.mp hy).1⟩
      exact differs_at hu hv hvu he (by simpa only [clip_apply _ hm] using congrFun hi y)
    exact hf.missing h hx hz hxz (eq₁.symm ▸ hn)
  refine ⟨u,hu,fun z hz => ?_⟩
  by_cases hxz : x = z
  · exact hxz ▸ hh
  exact hf.missing h hx hz hxz hn

theorem First.exists_silent (hf : First R P S T) (h : S ⊆ T)
    (hlt : #(supp R P S) < #(supp R P T)) (hc : 1 < #(T \ S)) :
    ∃ w ∈ supp R P T, ∀ z ∈ T \ S, clip (T.erase z) w ∉ supp R P (T.erase z) := by
  obtain ⟨u,hu,v,hv,hne,he⟩ := split_of_growth h hlt
  obtain ⟨x,hx,hd⟩ := exists_diff hv hu hne
  have hm : x ∈ T \ S := mem_sdiff.mpr ⟨hx,fun hs => hd (by
    simpa only [clip_apply _ hs] using congrFun he x)⟩
  obtain ⟨y,hy,hxy⟩ := exists_mem_ne hc x
  by_cases hn : clip (insert x S) u ∈ supp R P (insert x S)
  · apply hf.silent h hm hy hxy.symm hv
    intro hv'
    have hi := clip_inj (subset_insert x S) (hf.ins h hm hy hxy.symm) hv' hn
      (by rw [clip_clip (subset_insert x S),clip_clip (subset_insert x S),he])
    exact hd (by simpa only [clip_apply _ (mem_insert_self x S)] using congrFun hi x)
  exact hf.silent h hm hy hxy.symm hu hn

theorem silent_gain (h : S ⊆ T) (hu : u ∈ supp R P T)
    (hn : ∀ x ∈ T \ S, clip (T.erase x) u ∉ supp R P (T.erase x)) :
    #(supp R P S) + #(T \ S) ≤ #(supp R P T) := by
  have hex (x : X) (hx : x ∈ T \ S) :
      ∃ v ∈ supp R P T, v ≠ u ∧ clip (T.erase x) v = clip (T.erase x) u :=
    neighbor (erase_subset _ _) hu (hn x hx)
  choose! f hf hne he using hex
  have hfi : Set.InjOn f ↑(T \ S) := by
    intro x hx y hy hh
    by_contra hd
    have hm := mem_erase.mpr ⟨hd,(mem_sdiff.mp hx).1⟩
    apply differs_at hu (hf x hx) (hne x hx) (he x hx)
    rw [hh]
    simpa only [clip_apply _ hm] using congrFun (he y hy) x
  let D := (T \ S).image f
  have hd : D ⊆ supp R P T := image_subset_iff.mpr hf
  have hsub : supp R P S ⊆ ((supp R P T) \ D).image (clip S) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (supp_subset h hv)
    by_cases hh : w ∈ D
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      refine mem_image.mpr ⟨u,mem_sdiff.mpr ⟨hu,?_⟩,?_⟩
      · intro h0
        obtain ⟨z,hz,hzu⟩ := mem_image.mp h0
        exact hne z hz hzu
      rw [← clip_clip (le_drop h hx) (f x), he x hx, clip_clip (le_drop h hx)]
    exact mem_image.mpr ⟨w,mem_sdiff.mpr ⟨hw,hh⟩,rfl⟩
  have hh := (card_le_card hsub).trans card_image_le
  have hcard : #D = #(T \ S) := card_image_iff.mpr hfi
  rw [← hcard,← card_sdiff_add_card_eq_card hd]
  exact Nat.add_le_add_right hh _

theorem First.gain (hf : First R P S T) (h : S ⊆ T)
    (hlt : #(supp R P S) < #(supp R P T)) :
    #(supp R P S) + #(T \ S) ≤ #(supp R P T) := by
  by_cases hc : 1 < #(T \ S)
  · obtain ⟨w,hw,hn⟩ := hf.exists_silent h hlt hc
    exact silent_gain h hw hn
  omega

end Noise

end QGCT.Masking
