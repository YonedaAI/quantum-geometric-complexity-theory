module

public import QGCT.Masking.Dichotomy
public import QGCT.Masking.Doubled

/-!
# A single even tensor has the same class-transfer threshold

The reconstruction certificate contracts just one tensor of order
twice the requested half-order. For necessity the larger class of
matches at a single order already contains all through-order matches.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Batch Filter Asymptotics

variable {n k B m : ℕ} {f g : BooleanFunction n}

theorem EvenAgreement.symm (h : EvenAgreement f g k) : EvenAgreement g f k :=
  fun xs => (h xs).symm

theorem EvenAgreement.response_eq (h : EvenAgreement f g k) (u : BooleanFunction n)
    (z : Fin m → BitString n) : response k u z f = response k u z g := by
  rw [response_contraction,response_contraction]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (h _)

theorem EvenAgreement.not_separates {H : BooleanFunction n → Prop} (h : EvenAgreement f g k)
    (hg : H g) : ¬ Separates k m f H := by
  rintro ⟨z,hz⟩
  have hh := hz g hg
  rw [← h.response_eq] at hh
  linarith only [hh,response_nonneg (k := k) f z f]

theorem EvenAgreement.size_le (h : EvenAgreement f g k) (hB : 0 < B) (hr : Resolves n B k) :
    size f ≤ reconstruction n B (size g) := by
  by_contra! hf
  exact h.not_separates (H := Small (size g)) le_rfl (circuit_converse hB hr hf)

theorem EvenAgreement.batchSize_le (h : EvenAgreement f g k)
    (hB : 0 < B) (hr : Resolves n B k) :
    batchSize f ≤ reconstruction n B (batchSize g) := by
  apply Nat.ceil_le.mpr
  by_contra! hf
  exact h.not_separates (H := Cheap (batchSize g)) (Nat.le_ceil _) (batch_converse hB hr hf)

variable {r : ℕ → ℕ}

theorem Scale.resolves_even (hr : Scale r) :
    ∃ d : ℕ, ∀ᶠ n in atTop, Resolves n (n^d) (r n) := by
  obtain ⟨d,hd⟩ := hr.resolves
  refine ⟨d,?_⟩
  filter_upwards [hd,eventually_ge_atTop 1] with n hn h1
  exact hn.trans (Nat.pow_le_pow_right (pow_pos h1 _) (by omega))

theorem Scale.even_size {f g : Tables} (hr : Scale r)
    (ha : ∀ n, EvenAgreement (f n) (g n) (r n))
    (hg : PolynomiallyBounded (fun n => size (g n))) :
    PolynomiallyBounded (fun n => size (f n)) := by
  obtain ⟨d,hd⟩ := hr.resolves_even
  apply (reconstruction_poly hg (B := fun n => n^d) (by fun_prop)).mono
  filter_upwards [hd,eventually_ge_atTop 1] with n hn h1
  exact (ha n).size_le (pow_pos h1 _) hn

theorem Scale.even_price {f g : Tables} (hr : Scale r)
    (ha : ∀ n, EvenAgreement (f n) (g n) (r n))
    (hg : PolynomiallyBounded (fun n => batchSize (g n))) :
    PolynomiallyBounded (fun n => batchSize (f n)) := by
  obtain ⟨d,hd⟩ := hr.resolves_even
  apply (reconstruction_poly hg (B := fun n => n^d) (by fun_prop)).mono
  filter_upwards [hd,eventually_ge_atTop 1] with n hn h1
  exact (ha n).batchSize_le (pow_pos h1 _) hn

theorem double_order_bigO (r : ℕ → ℕ) :
    (fun n => ((2 * r n : ℕ) : ℝ)) =O[atTop] (fun n => (r n : ℝ)) := by
  apply IsBigO.of_bound 2
  exact Eventually.of_forall fun n => by simp

theorem even_size_transfer_iff (r : ℕ → ℕ) :
    (∀ f g : Tables, (∀ n, EvenAgreement (f n) (g n) (r n)) →
      (PolynomiallyBounded (fun n => size (f n)) ↔
        PolynomiallyBounded (fun n => size (g n)))) ↔
      (fun n : ℕ => (n : ℝ) / Real.log n) =O[atTop] (fun n => (r n : ℝ)) := by
  constructor
  · intro ht
    exact ((size_transfer_iff (fun n => 2*r n)).mp
      (fun f g ha => ht f g fun n => ha n _ le_rfl)).trans (double_order_bigO r)
  intro hr f g ha
  have hs := (scale_iff_bigO r).mpr hr
  exact ⟨hs.even_size (fun n => (ha n).symm),hs.even_size ha⟩

theorem even_price_transfer_iff (r : ℕ → ℕ) :
    (∀ f g : Tables, (∀ n, EvenAgreement (f n) (g n) (r n)) →
      (PolynomiallyBounded (fun n => batchSize (f n)) ↔
        PolynomiallyBounded (fun n => batchSize (g n)))) ↔
      (fun n : ℕ => (n : ℝ) / Real.log n) =O[atTop] (fun n => (r n : ℝ)) := by
  constructor
  · intro ht
    exact ((price_transfer_iff (fun n => 2*r n)).mp
      (fun f g ha => ht f g fun n => ha n _ le_rfl)).trans (double_order_bigO r)
  intro hr f g ha
  have hs := (scale_iff_bigO r).mpr hr
  exact ⟨hs.even_price (fun n => (ha n).symm),hs.even_price ha⟩

end QGCT.Masking
