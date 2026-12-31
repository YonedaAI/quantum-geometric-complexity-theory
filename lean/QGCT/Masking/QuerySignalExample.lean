module

public import QGCT.Masking.QuerySignalPlace

/-!
# Comparing two places with equal cycle count and opposite return parity
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

open Mixed (once)

variable {P : Prop} {L z : ℝ}

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H) {T : ℕ → ℕ}

theorem inactive_covered (P : Place K) (ha : 0 < a) (hb : 0 < b)
    (hp : ¬ Magnitude.active H P) (D : ℕ → ℕ) (W : Schedule) :
    Covered W b (pair (Cycles.measured h s u P D a) (Joint.full W b)) := by
  rw [Cycles.measured_eq _ _ _ _ _ ha,window_read]
  filter_upwards [half_full (W := W) hb] with n hn
  intro f g hu
  refine ⟨?_,hn f g hu⟩
  rintro d _ ⟨_,hp',_⟩
  exact (hp hp').elim

theorem two_places (hα : 0 < α) (hl : α ≤ 1)
    (ha : 2 ≤ a) (hb : (2:ℝ)^α ≤ b) (he : b < 2)
    (hk : 2^(r+1) ≤ k) (hj : 0 < j)
    (hA : Base A) (hf : BelowFull A) (hd : PolynomiallyBounded D) :
    ∃ P Q : Place K, degree P = H.index ∧ degree Q = 2*H.index ∧
      Nat.gcd H.index (degree P) = Nat.gcd H.index (degree Q) ∧
      let C R := Cycles.measured h s u R (fun _ => k) a
      let T := Joint.full (once D j) b
      Everywhere α r (C P) ∧ Everywhere α r T ∧
        Classification α A r (pair (C P) T) (Coverage A D) ∧
          Everywhere α r (pair (C Q) T) := by
  have hi : 0 < H.index := by
    have hh := index_mul_card K p l H
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,zero_mul] at hh
    exact NeZero.ne l hh.symm
  obtain ⟨P,hP⟩ := degree_place_exists K p hi
  obtain ⟨Q,hQ⟩ := degree_place_exists K p (by positivity : 0<2*H.index)
  have hu : Nat.gcd H.index (degree Q) = H.index := by
    rw [hQ,Nat.gcd_eq_left (dvd_mul_left _ _)]
  have hw : Odd (degree P / Nat.gcd H.index (degree P)) := by
    rw [hP,Nat.gcd_self,Nat.div_self hi]
    exact odd_one
  have hx : ¬ Magnitude.active H Q := by
    rw [Magnitude.active,hu,hQ,Nat.mul_div_cancel _ hi]
    exact Nat.not_odd_iff_even.mpr even_two
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb
  obtain ⟨hh,ho,hc⟩ := place_activation h s u P hα hl ha hb he hk hj hA hf hd
  refine ⟨P,Q,hP,hQ,by rw [hu,hP,Nat.gcd_self],hh,ho,hc.iff (and_iff_right hw),?_⟩
  exact (inactive_covered h s u Q (by linarith : 0<a) hb' hx _ _).everywhere hl
    (once_window hd j) hb' he r

def calls (n : ℕ) := n / Nat.log 2 n

theorem calls_poly : PolynomiallyBounded calls :=
  (show PolynomiallyBounded id by fun_prop).mono_of_le fun _ => Nat.div_le_self ..

theorem calls_coverage : Coverage id calls := by
  refine ⟨1,?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [one_mul]
  exact (Nat.lt_mul_div_succ n (Nat.log_pos (by decide) hn)).le

theorem id_below : BelowFull id := by
  rintro ⟨d,hd⟩
  obtain ⟨n,hn,hh⟩ := (hd.and (power_domination d)).exists
  exact hh.not_ge hn

/-- A fixed arithmetic comparison for each positive cycle count. -/
def sample_place (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (c : ℕ) [NeZero c] (r : ℕ) (P : Place K) : Magnitude.Tests :=
  let H := quadratic_step K p c
  let h : 2 ∣ Nat.card H := (step_card K p c).symm ▸ dvd_refl _
  let _ := Fintype.ofFinite (Gal(Extension K p (2*c) / K) ⧸ H)
  Cycles.measured h (CosetSection.chosen H) (CosetSection.chosen H) P
    (fun _ => 2^(r+1)) 2

theorem polynomial_example (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (c : ℕ) [NeZero c] (r : ℕ) (hj : 0 < j) :
    ∃ P Q : Place K, degree P = c ∧ degree Q = 2*c ∧
      let C := sample_place K p c r
      let T := Joint.full (once calls j) ((2:ℝ)^(1/2:ℝ))
      Everywhere (1/2) r (C P) ∧ Everywhere (1/2) r T ∧
        Retains size (1/2) id r (pair (C P) T) ∧
        Retains batchSize (1/2) id r (pair (C P) T) ∧
        Everywhere (1/2) r (pair (C Q) T) := by
  let H := quadratic_step K p c
  let h : 2 ∣ Nat.card H := (step_card K p c).symm ▸ dvd_refl _
  let _ := Fintype.ofFinite (Gal(Extension K p (2*c) / K) ⧸ H)
  let v := CosetSection.chosen H
  have he : (2:ℝ)^(1/2:ℝ) < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      (by norm_num : (1:ℝ)/2<1)
  obtain ⟨P,Q,hP,hQ,_,h₁,h₂,hh,h₃⟩ := two_places h v v (by norm_num : (0:ℝ)<1/2)
    (by norm_num) le_rfl le_rfl he (le_refl (2^(r+1))) hj
    (Eventually.of_forall fun _ => le_rfl : Base id) id_below calls_poly
  exact ⟨P,Q,hP.trans (step_index K p c),hQ.trans (by rw [show H.index = c from step_index K p c]),
    h₁,h₂,hh.gates.mpr calls_coverage,hh.prices.mpr calls_coverage,h₃⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
