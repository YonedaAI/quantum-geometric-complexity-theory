module

public import QGCT.Periodic.Permutation
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# Enough primitive words to perform a spectral replacement
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Function Finset

theorem points_dvd {W : Type*} [Fintype W] (σ : Equiv.Perm W) (d : ℕ) :
    d ∣ points σ d := by
  let G := Subgroup.zpowers σ
  let f : W → Set W := MulAction.orbit G
  let s : Finset W := univ.filter fun w => minimalPeriod σ w = d
  have he (w : W) : minimalPeriod σ w = (f w).ncard := by
    rw [← Set.fintypeCard_eq_ncard]
    exact MulAction.minimalPeriod_eq_card σ w
  change d ∣ s.card
  rw [card_eq_sum_card_fiberwise (f := f) (t := s.image f)
    (fun w hw => mem_image_of_mem f hw)]
  apply dvd_sum
  intro t ht
  obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
  have hm : (f w).ncard = d := (he w).symm.trans (mem_filter.mp hw).2
  have eqn : ((s.filter (fun v => f v = f w) : Finset W) : Set W) = f w := by
    ext v
    rw [mem_coe,mem_filter]
    constructor
    · exact fun h => MulAction.orbit_eq_iff.mp h.2
    · intro hv
      have hev : f v = f w := MulAction.orbit_eq_iff.mpr hv
      exact ⟨mem_filter.mpr ⟨mem_univ _,by rw [he,hev,hm]⟩,hev⟩
  rw [← Set.ncard_coe_finset,eqn,hm]

variable {A : Type*} [Fintype A] {x : A → ℕ} {L d : ℕ}

theorem least_word (hx : ∃ i, 1 < x i) (hd : 0 < d) (hl : d ≤ L) :
    0 < points (rot x L) d := by
  obtain ⟨i,hi⟩ := hx
  let letters (j : ℕ) : Fin (x i) := if d ∣ j then ⟨1,hi⟩ else ⟨0,by omega⟩
  have hp : Function.Periodic letters d := by
    intro j
    simp [letters]
  let w : Space x L := ⟨i,letters,d,hd,hl,hp⟩
  have hper : IsPeriodicPt (rot x L) d w := by
    change (⇑(rot x L))^[d] w = w
    rw [← Equiv.Perm.coe_pow]
    exact (fixed w).mpr hp
  refine card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  refine Nat.dvd_antisymm hper.minimalPeriod_dvd ?_
  let m := minimalPeriod (rot x L) w
  have he : (rot x L ^ m) w = w := by
    rw [Equiv.Perm.coe_pow]
    exact isPeriodicPt_minimalPeriod _ _
  have ht : letters (0+m) = letters 0 := (fixed w).mp he 0
  by_contra hn
  have hnm : ¬ d ∣ m := hn
  simp [letters,hnm] at ht

def necklaces (x : A → ℕ) (L d : ℕ) := points (rot x L) d / d

theorem necklace_points (x : A → ℕ) (L d : ℕ) :
    necklaces x L d * d = points (rot x L) d := Nat.div_mul_cancel (points_dvd _ _)

theorem supply (hx : ∃ i, 1 < x i) (hd : 0 < d) (hl : d ≤ L) :
    0 < necklaces x L d := by
  have h := least_word hx hd hl
  rw [← necklace_points] at h
  exact Nat.pos_of_mul_pos_right h

end QGCT.Periodic
