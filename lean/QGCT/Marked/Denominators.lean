module

public import QGCT.Marked.Jump

/-!
# Rational measurements and denominator growth
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


variable {W : Type*} [Fintype W] [DecidableEq W] {n d L : ℕ}
  {U : Matrix W W ℂ} {v : W → ℂ} {m : ℕ → ℝ}

theorem clears (B : ℕ) (r : ℚ) :
    IsIntegral ℤ ((B : ℂ) * (r : ℂ)) ↔ r.den ∣ B := by
  rw [← Rat.cast_natCast (α := ℂ) B,← Rat.cast_mul,rational]
  constructor
  · rintro ⟨z,hz⟩
    by_cases hB : B = 0
    · rw [hB]; exact dvd_zero _
    have he : Rat.divInt z B = r := by
      rw [Rat.divInt_eq_div,Int.cast_natCast,hz,mul_comm,mul_div_cancel_right₀ _ (by positivity)]
    exact Int.natCast_dvd_natCast.mp (he ▸ Rat.den_dvd z B)
  · rintro ⟨b,rfl⟩
    exact ⟨r.num * b,by
      rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← Rat.den_mul_eq_num]
      ring⟩

def common (u : ℕ → ℚ) (d : ℕ) := (range d).lcm (fun j => (u j).den)

theorem jump_of_denominator {u : ℕ → ℚ}
    (hm : ∀ i, i ≤ d → m i = (u i : ℝ)) (hd : ¬(u d).den ∣ common u d) : Jump m d := by
  refine ⟨common u d,fun i hi => ?_,?_⟩
  · rw [hm i hi.le,Complex.ofReal_ratCast,clears]
    exact Finset.dvd_lcm (f := fun j => (u j).den) (mem_range.mpr hi)
  · rw [hm d le_rfl,Complex.ofReal_ratCast,clears]
    exact hd

theorem Matches.denominator (hv : Matches U v m L) (hn : 0 < n) (hu : U ^ n = 1)
    (hd : d ≤ L) {u : ℕ → ℚ} (hm : ∀ i, i ≤ d → m i = (u i : ℝ))
    (hg : ¬(u d).den ∣ common u d) : 2*d ≤ Fintype.card W :=
  hv.jump hn hu hd (jump_of_denominator hm hg)

theorem rational_atom {r : ℚ} (hr : 1 < r.den) (hL : 0 < L) :
    Jump (fun i => (r : ℝ) ^ i) L := by
  apply jump_of_denominator (u := fun i => r ^ i) (fun i _ => by simp)
  intro hd
  have ht : common (fun i => r ^ i) L ∣ r.den ^ (L-1) := by
    refine Finset.lcm_dvd fun i hi => ?_
    rw [Rat.den_pow]
    exact Nat.pow_dvd_pow _ (Nat.le_sub_one_of_lt (mem_range.mp hi))
  rw [Rat.den_pow] at hd
  have := (Nat.pow_dvd_pow_iff_le_right hr).mp (hd.trans ht)
  omega

end QGCT.Marked
