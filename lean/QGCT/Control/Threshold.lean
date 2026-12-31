module

public import QGCT.Control.Pulse

/-!
# Exact gate count for an observable qubit transition
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

open Real

variable {k : ℕ} {t : ℝ}

theorem crossover {x : ℝ} (hu : x ≤ π/6) (h : π/6 ≤ k*x) :
    ∃ n ≤ k, π/6 ≤ n*x ∧ n*x ≤ π/3 := by
  have hs : ∃ n : ℕ, π/6 ≤ n*x := ⟨k,h⟩
  refine ⟨Nat.find hs,Nat.find_min' hs h,Nat.find_spec hs,?_⟩
  have hn := Nat.find_spec hs
  cases he : Nat.find hs with
  | zero =>
    rw [he,Nat.cast_zero,zero_mul] at hn
    linarith [pi_pos]
  | succ n =>
    have hm := lt_of_not_ge (Nat.find_min hs (show n < Nat.find hs by omega))
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith

theorem price (ht : 0 ≤ t) (hu : t ≤ 1/2) (k : ℕ) :
    Achieves t k ↔ π/6 ≤ k * arcsin t := by
  have hh : t ≤ 1 := by linarith
  refine ⟨speed_limit ht hh,fun h => ?_⟩
  have hb : arcsin t ≤ π/6 := by
    have hs := arcsin_le_arcsin (hu.trans_eq sin_pi_div_six.symm)
    rwa [arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])] at hs
  obtain ⟨n,hn,hl,hr⟩ := crossover hb h
  exact ⟨pulse n,by rwa [pulse_price],pulse_hits ht hh hl hr⟩

theorem finite_iff (ht : 0 ≤ t) (hu : t ≤ 1/2) : (∃ k, Achieves t k) ↔ 0 < t := by
  constructor
  · rintro ⟨k,hk⟩
    have hh := (price ht hu k).mp hk
    apply lt_of_le_of_ne ht
    rintro rfl
    rw [arcsin_zero,mul_zero] at hh
    linarith [pi_pos]
  intro hp
  have hs := arcsin_pos.mpr hp
  obtain ⟨k,hk⟩ := exists_nat_gt (π/6 / arcsin t)
  exact ⟨k,(price ht hu k).mpr ((div_lt_iff₀ hs).mp hk).le⟩

end QGCT.Control
