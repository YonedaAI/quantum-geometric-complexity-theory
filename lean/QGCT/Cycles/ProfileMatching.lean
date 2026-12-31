module

public import QGCT.Cycles.ProfileSignals

/-!
# A nonzero determinant term forces a common permutation of the profiles
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Profiles

open Marking
variable {I K : Type*}

variable [Field K] [Fintype I] [Nonempty I]
    {u v w : Data I K} {D : Tables α I}

theorem mid_combination (h : Mix S freely u v) (i : I) :
    ∃ a : I → K, ∀ j, v (mid i) j=∑ k, a k*u (mid k) j := by
  obtain ⟨b,hb,he⟩ := h (mid i)
  refine ⟨b ∘ mid,fun j => ?_⟩
  rw [he,← sum_subset (subset_univ (univ.image (mid (I:=I)))) ?_,sum_image]
  · rfl
  · intro x _ y _ hxy
    simpa [mid] using hxy
  intro z _ hz
  suffices b z=0 by rw [this,zero_mul]
  by_contra hn
  have hh := congrArg Prod.fst (hb z hn)
  rcases z with _|k|k|k <;> simp [Stage.tag,freely,mid] at hh
  exact hz (mem_image.mpr ⟨k,mem_univ _,rfl⟩)

theorem compare_support (h : Mix S (compare D) seed u)
    {i j : I} (hn : u (mid i) (some j)≠0) :
    ∀ a∈S, D.left a j=D.right a i := by
  apply (compare_iff _ _ _).mp
  by_contra ht
  apply hn
  apply h.vanish
  intro z he
  have hz : z≠start j := by rintro rfl; contradiction
  simp [seed,entry,hz]

theorem match_of_pure {L : List I} (hn : L.Nodup)
    (he : Evolves S (stages D L) seed w) (hp : Pure w) : Balanced D S := by
  rw [stages,List.append_assoc] at he
  obtain ⟨u,ha,v,hb,hc⟩ : ∃ u, Mix S (compare D) seed u ∧
      ∃ v, Mix S freely u v ∧ Evolves S (bypass L ++ [merge]) v w := he
  choose d hd using survive hn ha hb hc hp
  choose a ha' using mid_combination hb
  let A : Matrix I I K := Matrix.of fun i j => u (mid i) (some j)
  let B : Matrix I I K := Matrix.of fun i j => d i*a i j
  have hinv : B*A=1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [A,B,of_apply,mul_assoc]
    rw [← Finset.mul_sum,← ha',← hd]
    simp [seed,start,entry,Matrix.one_apply]
  have hh := (Matrix.isUnit_det_of_left_inverse hinv).ne_zero
  rw [Matrix.det_apply] at hh
  obtain ⟨π,_,hπ⟩ := exists_ne_zero_of_sum_ne_zero hh
  have hne : ∏ i, A (π i) i ≠ 0 := fun hz => hπ (by rw [hz,smul_zero])
  exact ⟨π,fun i => compare_support ha (prod_ne_zero_iff.mp hne i (mem_univ _))⟩

end Profiles

end Switching

end QGCT.Cycles
