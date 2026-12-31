module

public import QGCT.Return.Local

/-!
# All closed points retaining the periodic rank over a finite extension
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Cslib Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
variable {I X α : Type*} [Fintype I] [DecidableEq I]
variable {A : Matrix I I ℂ} {n : ℕ}

open Langlands.Arithmetic

theorem quotient_dvd {d L : ℕ} (h : 0 < L) (m : ℕ) :
    d / Nat.gcd L d ∣ m ↔ d ∣ L*m := by
  constructor
  · rintro ⟨j,rfl⟩
    rw [←mul_assoc,←align d L h,mul_assoc]
    exact dvd_mul_right _ _
  intro hd
  have hg := Nat.gcd_pos_of_pos_left d h
  apply (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right L d), ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left L d)]

theorem visible_degree {d L m : ℕ} (h : 0 < L) (a : ℕ) (hm : Odd m) :
    d ∣ 2^a * m ∧ ¬ Even (d / Nat.gcd L d) ↔ d ∣ Nat.gcd (2^a) L * m := by
  rw [←Nat.gcd_mul_right]
  constructor
  · rintro ⟨hd,he⟩
    apply Nat.dvd_gcd hd
    apply (quotient_dvd h m).mp
    have hg := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right L d)
    exact ((Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp he)).pow_right a).dvd_of_dvd_mul_left
      (hg.trans hd)
  intro hd
  refine ⟨hd.trans (Nat.gcd_dvd_left _ _),?_⟩
  intro he
  apply Nat.not_even_iff_odd.mpr hm
  exact even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans
    ((quotient_dvd h m).mpr (hd.trans (Nat.gcd_dvd_right _ _))))

variable (k : Type*) [Field k] [Fintype k]

def visible (L n : ℕ) := (splitPlaces k n).filter (fun P => ¬Blind L P)

theorem odd_positive {m : ℕ} (hm : Odd m) : 0 < m := by
  obtain ⟨r,rfl⟩ := hm
  exact Nat.succ_pos _

theorem visible_eq {L m : ℕ} (h : 0 < L) (a : ℕ) (hm : Odd m) :
    visible k L (2^a*m) = splitPlaces k (Nat.gcd (2^a) L * m) := by
  have hh : 0 < m := odd_positive hm
  ext P
  rw [visible,mem_filter,mem_splitPlaces k (by positivity),
      mem_splitPlaces k (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ h) hh)]
  exact visible_degree h a hm

theorem population {L m : ℕ} (h : 0 < L) (a : ℕ) (hm : Odd m) :
    (∑ P ∈ visible k L (2^a*m), degree P) = Nat.card k ^ (Nat.gcd (2^a) L * m) := by
  rw [visible_eq k h a hm,sum_degree_splitPlaces k
    (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ h) (odd_positive hm))]
end QGCT.Return
