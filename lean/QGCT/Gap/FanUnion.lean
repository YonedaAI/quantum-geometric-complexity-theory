module

public import QGCT.Gap.FanPools

/-!
# The union finishes the last output for free

Every distinguished bit appears in both polarities in the union.
Thus the two compared inputs agree on all distinguished positions.
This resolves the only remaining drops within the bottom band and
hence by reflection within the top band as well.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fan

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {m : ℕ} (hm : 3 ≤ m) {x y : Input m}

theorem side_low (hx : small x) : side hm x = true := by simp [side,extend,hx]

theorem side_high (hx : small (mirror x)) : side hm x = false := by
  have hh := small_disjoint hm hx
  rw [mirror_mirror] at hh
  simp [side,extend,hx,hh]

theorem side_mid (hx : ¬ small x) (hy : ¬ small (mirror x)) :
    target hm x = side hm x := by
  simp [target_mid hm hx hy,side,extend,hx,hy]

theorem compare (h : x ≤ y) (hs : side hm x = true → side hm y = true)
    (hl : small x → small y → target hm x = true → target hm y = true)
    (hu : small (mirror y) → small (mirror x) →
      target hm (mirror y) = true → target hm (mirror x) = true) :
    target hm x = true → target hm y = true := by
  by_cases hy : small y
  · exact hl (small_mono h hy) hy
  by_cases hx : small (mirror x)
  · have hh := hu (small_mono (mirror_le h) hx) hx
    rw [target_dual hm y,target_dual hm x] at hh
    simp only [Bool.not_eq_true'] at hh
    exact fun a => Bool.eq_true_of_not_eq_false fun b => Bool.false_ne_true ((hh b).symm.trans a)
  intro ht
  have hh : side hm x = true := by
    by_cases he : small x
    · exact side_low hm he
    rw [← side_mid hm he hx]
    exact ht
  have he : ¬small (mirror y) := fun h => Bool.false_ne_true ((side_high hm h).symm.trans (hs hh))
  rw [side_mid hm hy he]
  exact hs hh

theorem low_front (h : x ≤ y) (hf : front x = front y) (hx : small x) (hy : small y) :
    target hm x = true → target hm y = true := by
  have hs := weight_split x
  have ht := weight_split y
  rw [hf] at hs
  have hu : tail x ≤ tail y := fun j => h (Fin.natAdd m j)
  have hh := BitString.monotone_weight hu
  rw [target_low hm hx,target_low hm hy]
  simp only [rest,active,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not]
  omega

theorem ready {S : Pool (m+(m+m))} (hd : DualPool S) (hb : base hm ⊆ S)
    (hn : ∀ i : Fin m, negative (Fin.castAdd (m+m) i) ∈ S) :
    Run (invariantRules (m+(m+m)) 2) {S} {{target hm}} 0 := by
  apply hull_run
  apply Set.singleton_subset_iff.mpr
  apply (dual_hull hd).mpr
  refine ⟨target_dual hm,?_⟩
  intro x y h
  have hxy := h.le (show inputs _ ⊆ S from Set.subset_union_left.trans hb)
  have he : front x = front y := funext fun i => negative_equal (i := Fin.castAdd (m+m) i) h hxy (hn i)
  have hs : side hm ∈ S := hb (by simp [base])
  exact compare hm hxy (h _ hs) (low_front hm hxy he)
    (low_front hm (mirror_le hxy) (congrArg mirror he.symm))

end QGCT.Gap.Slices.Fan
