module

public import QGCT.Periodic.Optimal
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The unique short-period multiplicities of a permutation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset Function ArithmeticFunction

variable {W : Type*} [Fintype W] {L d : ℕ}

def points (σ : Equiv.Perm W) (k : ℕ) :=
  (univ.filter fun w => minimalPeriod σ w = k).card

theorem point_sum (σ : Equiv.Perm W) (hd : 0 < d) :
    (∑ k ∈ d.divisors, points σ k) = (fixedPoints ⇑(σ ^ d)).ncard := by
  unfold points
  rw [sum_card_fiberwise_eq_card_filter,← Set.fintypeCard_eq_ncard]
  change _ = Fintype.card {w // (σ ^ d) w = w}
  rw [Fintype.card_subtype]
  congr 1
  apply filter_congr
  intro w _
  rw [Nat.mem_divisors,and_iff_left hd.ne',← isPeriodicPt_iff_minimalPeriod_dvd,
    Equiv.Perm.coe_pow]
  rfl

theorem point_bound (σ : Equiv.Perm W) (L : ℕ) :
    ∑ i ∈ range L, points σ (i+1) ≤ Fintype.card W := by
  rw [← Nat.Ico_zero_eq_range,Finset.sum_Ico_add' (fun i => points σ i) 0 L 1]
  simp only [Nat.zero_add]
  unfold points
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le _ _).trans_eq card_univ

variable {A : Type*} [Fintype A] (x : A → ℕ)

theorem rotates_sum (L : ℕ) (hd : 0 < d) (hl : d ≤ L) :
    (∑ k ∈ d.divisors, points (rot x L) k) = ∑ i, x i ^ d := by
  rw [point_sum _ hd,count x hd hl]

theorem points_card (L : ℕ) :
    ∑ i ∈ range L, points (rot x L) (i+1) = Fintype.card (Space x L) := by
  rw [← Nat.Ico_zero_eq_range,Finset.sum_Ico_add' (fun i => points (rot x L) i) 0 L 1]
  simp only [Nat.zero_add]
  unfold points
  rw [← card_eq_sum_card_fiberwise,card_univ]
  intro w _
  obtain ⟨j,hj,hl,hp⟩ := w.2.property
  have he : IsPeriodicPt (rot x L) j w := by
    change (⇑(rot x L))^[j] w = w
    rw [← Equiv.Perm.coe_pow]
    exact (fixed w).mpr hp
  exact mem_Ico.mpr ⟨he.minimalPeriod_pos hj,Nat.lt_succ_of_le
    ((Nat.le_of_dvd hj he.minimalPeriod_dvd).trans hl)⟩

theorem unique_short {R : Type*} [Ring R] {f g : ℕ → R}
    (h : ∀ d : ℕ, 0 < d → d ≤ L → (∑ k ∈ d.divisors, f k) = ∑ k ∈ d.divisors, g k)
    (hd : 0 < d) (hl : d ≤ L) : f d = g d := by
  let S : Set ℕ := Set.Icc 1 L
  have hs : ∀ m n, m ∣ n → n ∈ S → m ∈ S := fun m n hm hn =>
    ⟨Nat.pos_of_dvd_of_pos hm hn.1,(Nat.le_of_dvd hn.1 hm).trans hn.2⟩
  let t := fun n : ℕ => ∑ k ∈ n.divisors, g k
  have hf := (sum_eq_iff_sum_mul_moebius_eq_on (f := f) (g := t) S hs).mp
    (fun i hi he => h i hi he.2) d hd ⟨hd,hl⟩
  have hg := (sum_eq_iff_sum_mul_moebius_eq_on (f := g) (g := t) S hs).mp
    (fun _ _ _ => rfl) d hd ⟨hd,hl⟩
  exact hf.symm.trans hg

end QGCT.Periodic
