module

public import QGCT.Masking.Dichotomy

/-!
# Exact marking scale for the induced matrix and local factor tests

One constant field extension, one even-order subgroup and one choice
of section may be fixed throughout. For the determinant test even the
place can be fixed in advance, subject only to its degree being odd.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open FiniteField QGCT.Langlands QGCT.Langlands.Arithmetic QGCT.Moments
open Filter Asymptotics

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

theorem simultaneous_size_transfer_iff (r : ℕ → ℕ) :
    (∀ f g : Tables, (∀ n, ∀ S : Finset (BitString n), S.card ≤ r n →
      SimultaneousFrob h s (translates (f n)) (translates (g n)) S) →
      (PolynomiallyBounded (fun n => size (f n)) ↔
        PolynomiallyBounded (fun n => size (g n)))) ↔
      (fun n : ℕ => (n : ℝ) / Real.log n) =O[atTop] (fun n => (r n : ℝ)) := by
  simp_rw [← agreement_iff_simultaneous h s]
  exact size_transfer_iff r

theorem simultaneous_price_transfer_iff (r : ℕ → ℕ) :
    (∀ f g : Tables, (∀ n, ∀ S : Finset (BitString n), S.card ≤ r n →
      SimultaneousFrob h s (translates (f n)) (translates (g n)) S) →
      (PolynomiallyBounded (fun n => batchSize (f n)) ↔
        PolynomiallyBounded (fun n => batchSize (g n)))) ↔
      (fun n : ℕ => (n : ℝ) / Real.log n) =O[atTop] (fun n => (r n : ℝ)) := by
  simp_rw [← agreement_iff_simultaneous h s]
  exact price_transfer_iff r

theorem odd_place_size_transfer_iff (r : ℕ → ℕ) {P : Place K} (hp : Odd (degree P)) :
    (∀ f g : Tables, (∀ n, ∀ S : Finset (BitString n), S.card ≤ r n →
      probeFactor h s (parityProbe (translates (f n)) S) P =
        probeFactor h t (parityProbe (translates (g n)) S) P) →
      (PolynomiallyBounded (fun n => size (f n)) ↔
        PolynomiallyBounded (fun n => size (g n)))) ↔
      (fun n : ℕ => (n : ℝ) / Real.log n) =O[atTop] (fun n => (r n : ℝ)) := by
  simp_rw [← agreement_iff_odd_place h s t _ _ _ hp]
  exact size_transfer_iff r

theorem odd_place_price_transfer_iff (r : ℕ → ℕ) {P : Place K} (hp : Odd (degree P)) :
    (∀ f g : Tables, (∀ n, ∀ S : Finset (BitString n), S.card ≤ r n →
      probeFactor h s (parityProbe (translates (f n)) S) P =
        probeFactor h t (parityProbe (translates (g n)) S) P) →
      (PolynomiallyBounded (fun n => batchSize (f n)) ↔
        PolynomiallyBounded (fun n => batchSize (g n)))) ↔
      (fun n : ℕ => (n : ℝ) / Real.log n) =O[atTop] (fun n => (r n : ℝ)) := by
  simp_rw [← agreement_iff_odd_place h s t _ _ _ hp]
  exact price_transfer_iff r

end QGCT.Masking
