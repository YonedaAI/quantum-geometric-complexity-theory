module

public import QGCT.Masking.NoiseEnergy

/-!
# Parity detection by discrepant patterns

Choose a largest set S on which the support of the count discrepancy
detects every nonempty parity. This is a linear version of the stable
support argument. A first increase produces two discrepancies differing
at just one coordinate for each new position.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Noise

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    {R P : I → X → Bool} {S T : Finset X} {u v : X → Bool}

def Detect (S : Finset X) (B : Finset (X → Bool)) : Prop :=
  ∀ y : X → Bool, (∀ u ∈ B, test u y = 1) → ∀ x ∈ S, y x = false

theorem test_clip (S : Finset X) (u y : X → Bool) :
    test (clip S u) y = test u (clip S y) := by
  apply prod_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [clip,hx]

theorem test_drop {x : X} (hu : u ∈ supp R P T) (hv : v ∈ supp R P T)
    (hne : v ≠ u) (he : clip (T.erase x) v = clip (T.erase x) u)
    {y : X → Bool} (hyu : test u y = 1) (hyv : test v y = 1) : y x = false := by
  have hd := differs_at hu hv hne he
  have hh (z) (hz : z ∈ univ.erase x) : v z = u z := by
    have hzx := (mem_erase.mp hz).1
    by_cases hzt : z ∈ T
    · have hm := mem_erase.mpr ⟨hzx,hzt⟩
      simpa only [clip_apply _ hm] using congrFun he z
    rw [← clip_fixed hv,← clip_fixed hu]
    simp [clip,hzt]
  have hp : ∏ z ∈ univ.erase x, zs (v z && y z) = ∏ z ∈ univ.erase x, zs (u z && y z) :=
    prod_congr rfl fun z hz => by rw [hh z hz]
  rw [test,← mul_prod_erase _ _ (mem_univ x),hp] at hyv
  rw [test,← mul_prod_erase _ _ (mem_univ x)] at hyu
  cases hy : y x
  · rfl
  simp only [hy,Bool.and_true] at hyu hyv
  apply False.elim
  apply hd
  apply zs_injective
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hyu) (hyv.trans hyu.symm)

theorem First.neighbors (hf : First R P S T) (h : S ⊆ T)
    (hlt : #(supp R P S) < #(supp R P T)) (x : X) (hx : x ∈ T \ S) :
    ∃ u ∈ supp R P T, ∃ v ∈ supp R P T, v ≠ u ∧ clip (T.erase x) v = clip (T.erase x) u := by
  by_cases hc : 1 < #(T \ S)
  · obtain ⟨u,hu,hs⟩ := hf.exists_silent h hlt hc
    exact ⟨u,hu,neighbor (erase_subset _ _) hu (hs x hx)⟩
  have he : S = T.erase x := by
    apply eq_of_subset_of_card_le (le_drop h hx)
    have hh := card_sdiff_add_card_eq_card h
    rw [card_erase_of_mem (mem_sdiff.mp hx).1]
    omega
  rw [← he]
  exact split_of_growth h hlt

theorem First.detect (hf : First R P S T) (h : S ⊆ T)
    (hlt : #(supp R P S) < #(supp R P T)) (hs : Detect S (supp R P S)) :
    Detect T (supp R P T) := by
  intro y hy x hx
  have hn (z : X) (hz : z ∈ T \ S) : y z = false := by
    obtain ⟨u,hu,v,hv,hne,he⟩ := hf.neighbors h hlt z hz
    exact test_drop hu hv hne he (hy _ hu) (hy _ hv)
  by_cases hxs : x ∈ S
  · apply hs y _ x hxs
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (supp_subset h hu)
    have he : clip S y = clip T y := by
      funext z
      by_cases hz : z ∈ S
      · rw [clip_apply _ hz,clip_apply _ (h hz)]
      by_cases hzt : z ∈ T
      · simp [clip,hz,hzt,hn z (mem_sdiff.mpr ⟨hzt,hz⟩)]
      simp [clip,hz,hzt]
    rw [test_clip,he,← test_clip,clip_fixed hv,hy _ hv]
  exact hn x (mem_sdiff.mpr ⟨hx,hxs⟩)

theorem detecting_stable (R P : I → X → Bool) (d : ℕ) :
    ∃ S, #S ≤ d ∧ Detect S (supp R P S) ∧ Stable R P S d := by
  classical
  let U := univ.filter fun S : Finset X => #S ≤ d ∧ Detect S (supp R P S)
  have hu : ∅ ∈ U := by simp [U,Detect]
  obtain ⟨S,hs,hm⟩ := exists_max_image U card ⟨∅,hu⟩
  obtain ⟨_,hs,hd⟩ := mem_filter.mp hs
  refine ⟨S,hs,hd,fun T h ht => ?_⟩
  apply (supp_mono h).antisymm
  by_contra! hn
  obtain ⟨V,hsv,hvt,hl,hf⟩ := first_growth h hn
  have he : V ∈ U := mem_filter.mpr ⟨mem_univ _,(card_le_card hvt).trans ht,
    hf.detect hsv hl hd⟩
  have hh := eq_of_subset_of_card_le hsv (hm V he)
  exact hl.ne (congrArg (fun S => #(supp R P S)) hh)

end Noise

end QGCT.Masking
