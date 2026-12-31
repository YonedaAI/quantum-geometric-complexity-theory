module

public import QGCT.Masking.QueryMagnitudeThreshold

/-!
# The threshold as selection of one sufficiently high even order

The characterization allows unrestricted infinite sets of available
orders. It simplifies to eventual availability and a lower growth
bound when every order through a varying budget is measured. For
one tensor an eventual parity condition is also necessary.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Filter Asymptotics
open scoped Classical

namespace Coherent.Magnitude

variable {U : ℕ → Set ℕ} {r t : ℕ → ℕ} {A : ℕ → Prop}

theorem scaled (h : Scale r) (ht : ∀ᶠ n in atTop, min n (r n) ≤ t n) : Scale t := by
  apply (show PolynomiallyBounded (fun n => 2^(n/(r n+1))) from h).mono
  filter_upwards [ht] with n hn
  rcases le_total n (r n) with he|he
  · rw [min_eq_left he] at hn
    rw [Nat.div_eq_of_lt (by omega : n < t n+1),pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [min_eq_right he] at hn
  exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (Nat.add_le_add_right hn _) (by omega))

theorem scale_half (h : Scale r) : Scale (fun n => r n/2) := by
  obtain ⟨d,hd⟩ := h.resolves
  rw [scale_iff_bigO]
  apply ((scale_iff_bigO _).mp h).trans
  apply IsBigO.of_bound 3
  filter_upwards [hd] with n hn
  have hh := hn.pos
  simp only [Real.norm_natCast]
  exact_mod_cast (show r n ≤ 3*(r n/2) by omega)

theorem enough_iff : Enough U ↔ ∃ r, Scale r ∧ ∀ᶠ n in atTop, 2*r n ∈ U n := by
  rw [Enough,← scale_iff_bigO]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := h.resolves_even
    have hu (n : ℕ) : ∃ t, 0 < depth U n → depth U n ≤ t ∧ 2*t ∈ U n := by
      by_cases he : 0 < depth U n
      · obtain ⟨t,ht,hh⟩ := attained he
        exact ⟨t,fun _ => ⟨ht,hh⟩⟩
      exact ⟨0,fun hh => (he hh).elim⟩
    choose t ht using hu
    refine ⟨t,scaled h ?_,?_⟩
    · filter_upwards [hd] with n hn
      exact (min_le_right ..).trans (ht n hn.pos).1
    filter_upwards [hd] with n hn
    exact (ht n hn.pos).2
  rintro ⟨r,hr,hu⟩
  exact scaled hr (hu.mono fun _ hn => le_extent hn)

def interval (r : ℕ → ℕ) (A : ℕ → Prop) (n : ℕ) := {d | d ≤ r n ∧ A n}

def single (r : ℕ → ℕ) (A : ℕ → Prop) (n : ℕ) := {d | d = r n ∧ A n}

theorem interval_iff : Enough (interval r A) ↔
    (∀ᶠ n in atTop, A n) ∧ (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => (r n:ℝ)) := by
  rw [enough_iff,← scale_iff_bigO]
  constructor
  · rintro ⟨t,ht,hh⟩
    exact ⟨hh.mono (fun _ hn => hn.2),scaled ht (hh.mono fun n hn =>
      (min_le_right ..).trans (by have := hn.1;omega))⟩
  rintro ⟨ha,hr⟩
  exact ⟨_,scale_half hr,ha.mono fun _ hn => ⟨Nat.mul_div_le ..,hn⟩⟩

theorem single_iff : Enough (single r A) ↔
    (∀ᶠ n in atTop, A n ∧ Even (r n)) ∧
    (fun n : ℕ => (n:ℝ)/Real.log n) =O[atTop] (fun n => (r n:ℝ)) := by
  rw [enough_iff,← scale_iff_bigO]
  constructor
  · rintro ⟨t,ht,hh⟩
    exact ⟨hh.mono (fun n hn => ⟨hn.2,even_iff_exists_two_mul.mpr ⟨_,hn.1.symm⟩⟩),
      scaled ht (hh.mono fun n hn => (min_le_right ..).trans (by have := hn.1; omega))⟩
  rintro ⟨ha,hr⟩
  refine ⟨_,scale_half hr,ha.mono fun n hn => ⟨?_,hn.1⟩⟩
  obtain ⟨i,hi⟩ := hn.2
  omega

end Coherent.Magnitude

end QGCT.Masking
