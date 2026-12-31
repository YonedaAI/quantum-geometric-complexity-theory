module

public import QGCT.Gap.FanExact
public import Cslib.Foundations.Data.Fin.Tuple

/-!
# The period is unbounded at fixed decrease four

The two band boundaries, the bottom point and the top point give
an explicit descent rank. The first saving rules out smaller height.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fan

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {m : ℕ} (hm : 3 ≤ m) {x y : Input m}

def shape (x : Input m) :=
  band x + (active x).toNat + (!(active (mirror x))).toNat

theorem shape_le (x : Input m) : shape x ≤ 4 := by
  have := Bool.toNat_le (active x)
  have := Bool.toNat_le (!(active (mirror x)))
  unfold shape band
  split_ifs <;> omega

theorem shape_mono (m : ℕ) : Monotone (shape (m := m)) := by
  intro x y h
  have hh := Bool.le_iff_imp.mp (active_mono m h)
  have hu := Bool.le_iff_imp.mp (active_mono m (mirror_le h))
  apply Nat.add_le_add (Nat.add_le_add (band_mono m h) ?_)
  · cases hx : active (mirror x) <;> cases hy : active (mirror y) <;> simp [hx,hy] at hu ⊢
  cases hx : active x <;> cases hy : active y <;> simp [hx,hy] at hh ⊢

theorem shape_equal (h : x ≤ y) (he : shape x = shape y) :
    band x = band y ∧ active x = active y ∧ active (mirror x) = active (mirror y) := by
  have hw := band_mono m h
  have hh := Bool.le_iff_imp.mp (active_mono m h)
  have hu := Bool.le_iff_imp.mp (active_mono m (mirror_le h))
  unfold shape at he
  cases hx : active x <;> cases hy : active y <;>
    cases hx' : active (mirror x) <;> cases hy' : active (mirror y) <;>
    simp [hx,hy,hx',hy'] at hh hu he ⊢ <;> omega

theorem low_active (h : x ≤ y) (he : active x = active y) (hx : small x) (hy : small y) :
    target hm x = true → target hm y = true := by
  rw [target_low hm hx,target_low hm hy,he]
  simp only [Bool.or_eq_true]
  exact Or.imp (Bool.le_iff_imp.mp (rest_mono m h)) id

theorem shape_upper : decrease (panel {target hm}) ≤ 4 := by
  apply decrease_le_of_descentRank (rank := shape) _ shape_le
  refine ⟨shape_mono m,?_⟩
  intro x y h he
  change x ≤ y at h
  obtain ⟨hb,ha,hu⟩ := shape_equal h he
  apply panel_le.mpr
  intro f hf
  rw [Set.mem_singleton_iff.mp hf]
  exact compare hm h (base_band hm h hb _ (by simp [base])) (low_active hm h ha)
    (low_active hm (mirror_le h) hu.symm)

theorem height : decrease (panel {target hm}) = 4 := by
  apply le_antisymm (shape_upper hm)
  by_contra! hh
  have hd : DualPool {target hm} := by rintro _ ⟨⟩; exact target_dual hm
  have hs := small_height_batch hd (by omega) m
  exact (first_saving hm m).mpr le_rfl |>.ne hs

theorem essential : FourCube.UsesEveryBit (target hm) := by
  intro i
  cases i using Fin.addCases with
  | left j =>
    refine ⟨origin m,?_⟩
    let z := Function.update (origin m) (Fin.castAdd (m+m) j) true
    have hz : BitString.weight z = 1 := by
      unfold z
      rw [BitString.weight_update_true (by rfl)]
      simp [origin,BitString.weight]
    have ht : tail z = fun _ => false := by
      funext k
      exact Function.update_of_ne (Fin.castAdd_ne_natAdd j k).symm _ _
    change target hm z ≠ target hm (line j).a
    rw [target_low hm (by unfold small; omega),(alternates hm j).1]
    simp only [active,hz,rest,ht]
    simp [BitString.weight]
  | right k =>
    let j : Fin m := ⟨0,by omega⟩
    let w := block j false false
    have hw : BitString.weight w = 1 := by simp [w,block_weight]
    have hk : w (Fin.natAdd m k) = false := by
      cases k using Fin.addCases <;>
        simp only [w,block,Fin.append_left,Fin.append_right,unit,Bool.false_and]
    refine ⟨w,?_⟩
    let z := Function.update w (Fin.natAdd m k) true
    have hz : BitString.weight z = 2 := by
      unfold z
      rw [BitString.weight_update_true hk,hw]
    have hu : front z = front w := funext fun i =>
      Function.update_of_ne (Fin.castAdd_ne_natAdd i k) _ _
    have ht : BitString.weight (tail z) = 1 := by
      have hh := weight_split z
      have hb := weight_split w
      have he : BitString.weight (tail w) = 0 := by simp [w,block_tail]
      rw [hu] at hh
      omega
    rw [hk,Bool.not_false]
    change target hm z ≠ target hm (line j).b
    rw [target_low hm (by unfold small; omega),(alternates hm j).2.1]
    simp [rest,ht]

end QGCT.Gap.Slices.Fan
