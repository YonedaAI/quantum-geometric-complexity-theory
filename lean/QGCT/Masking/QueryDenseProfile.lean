module

public import QGCT.Masking.QueryDenseTail

/-!
# A uniform reference profile for every polynomial order bound

For fixed c and precision parameters, the detecting query count is
constant independently of the order bound. Every width may use a
different reference table chosen to cover that order bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise Filter
open scoped Classical

namespace Coherent.Dense

structure Profile (g : Tables) (D : ℕ → ℕ) (c t : ℕ) (a b z : ℝ) : Prop where
  easy : PolynomiallyBounded (fun n => size (g n))
  small : ∀ᶠ n in atTop, 2*⌊a^n⌋₊ ≤ 2^n
  high : ∀ᶠ n in atTop, ∀ j ≥ c, Quiet (g n) ⌊a^n⌋₊ j (D n + 2*t) z
  separates : ∀ᶠ n in atTop, Detects (g n) ⌊a^n⌋₊ c t b

variable {D : ℕ → ℕ} {g : Tables} {a b z u : ℝ} {c t : ℕ}

theorem Profile.quiet (h : Profile g D c t a b z) :
    ∀ᶠ n in atTop, Quiet (g n) ⌊a^n⌋₊ c (D n + 2*t) z :=
  h.high.mono fun _ hn => hn c le_rfl

theorem profile (ha : 1 < a) (hl : a < 2) (hb : 0 < b) (hz : 0 < z)
    (he : 2 < a*b) (hr : rate a c * z < 2^(c+1))
    (ht : 0 < t) (hk : 2^(c+1) * base a ^ t < 2^t)
    (hd : PolynomiallyBounded D) :
    ∃ g, Profile g D (c+1) t a b z := by
  let L := fun n => D n + 2*t + 2*(c+1)
  have hL : PolynomiallyBounded L := by unfold L;fun_prop
  choose g hg hu using fun n => Oscillation.reference n (L n)
  have hp := zero_lt_one.trans ha
  refine ⟨g,(Oscillation.poly hL).1.mono_of_le hg,?_,?_,?_⟩
  · filter_upwards [radius hp hl 1] with n hn
    rw [Nat.cast_one,mul_one] at hn
    exact_mod_cast (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ a^n))
      (by norm_num : (0:ℝ) ≤ 2)).trans hn
  · filter_upwards [high_room hL hp hl hz hr] with n hn
    intro j hj f hf m hm
    exact hn _ (hu n) j hj f hf m (hm.trans (Nat.le_add_right ..))
  filter_upwards [frame_room hL hp hk,radius hp hl (c+1),advantage ha hb he] with n hf hR hgap
  obtain ⟨E,_,hE⟩ := detects (Nat.succ_pos c) ht (le_refl t) (hu n)
    (Nat.le_add_left ..) (by positivity) hR hf
  refine ⟨E,fun f hs => ?_⟩
  have hs' : (edits f (g n):ℝ) ≤ a^n := by rw [hs]; exact Nat.floor_le (by positivity)
  rw [← hs] at hgap
  exact (hgap.trans_le (hE f hs')).trans_le
    (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))

theorem profile_at (hb : 1 < b) (hz : b < z) (he : rate (max 1 (2/b)) c * z < 2^(c+1)) :
    ∃ a : ℝ, 1 < a ∧ a < 2 ∧ ∃ t : ℕ, 0 < t ∧
      ∀ D, PolynomiallyBounded D → ∃ g, Profile g D (c+1) t a b z := by
  obtain ⟨a,ha,hl,hb',hz'⟩ := choose_rate hb he
  obtain ⟨t,ht,hk⟩ := choose_queries hl (c+1)
  have hp := zero_lt_one.trans hb
  exact ⟨a,ha,hl,t,ht,fun _ hd => profile ha hl hp (hp.trans hz) hb' hz' ht hk hd⟩

theorem separate (hc : 2 ≤ c) (hb : 1 < b) (he : b^2 < 2^(c+1)) :
    ∃ z a : ℝ, b < z ∧ 1 < a ∧ a < 2 ∧ ∃ t : ℕ, 0 < t ∧
      ∀ D, PolynomiallyBounded D → ∃ g, Profile g D c t a b z := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  obtain ⟨z,hz,h⟩ := choose_precision (by omega : 0 < c) hb he
  obtain ⟨a,hh,hl,h'⟩ := profile_at hb hz h
  exact ⟨z,a,hz,hh,hl,h'⟩

theorem Profile.hard (h : Profile g D c t a b z)
    (hu : 1 < u) (he : u^2 < a) (ha : a < 2) :
    ∀ᶠ n in atTop, ∃ f, edits f (g n) = ⌊a^n⌋₊ ∧ Strong f u := by
  filter_upwards [h.small,capacity_bound hu he] with n hn hh
  exact strong_exists _ hn (weak_bound hu (he.trans ha) n) hh

theorem Profile.blind (h : Profile g D c t a b z)
    (hu : 1 < u) (he : u^2 < a) (ha : a < 2) :
    ∀ᶠ n in atTop, ∀ (I : Type) [Fintype I] (P : Panel n I) (cycles : I → ℕ),
      16*⌊a^n⌋₊*work P cycles < 2^n →
      ∃ f, edits f (g n) = ⌊a^n⌋₊ ∧ Strong f u ∧
        ∀ i, distance (P.test i) (cycles i) (g n) f < P.gap i := by
  filter_upwards [h.small,capacity_bound hu he] with n hn hh
  exact fun _ _ P cycles => strong_blind P cycles _ hn (weak_bound hu (he.trans ha) n) hh

end Coherent.Dense

end QGCT.Masking
