module

public import QGCT.Masking.Scale
public import QGCT.Masking.Joint
public import QGCT.Moments.Classes

/-!
# Sharp order for preservation of polynomial resource bounds

The order may vary arbitrarily with the input width. If it dominates
width divided by log width, the polynomial margin from the scale lemma
allows the finite reconstruction bounds to transfer polynomial size
and polynomial batch price. Conversely one maximizer in a large
sample class detects every failure of that growth condition.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Batch QGCT.Voting Filter Asymptotics

variable {n k d : ℕ}

theorem Agreement.symm {f g : BooleanFunction n} (ha : Agreement f g k) :
    Agreement g f k := fun ℓ hℓ xs => (ha ℓ hℓ xs).symm

theorem Agreement.mono {f g : BooleanFunction n} (ha : Agreement f g k) (hd : d ≤ k) :
    Agreement f g d := fun ℓ hℓ => ha ℓ (hℓ.trans hd)

theorem batch_poly_of_size {g : Tables} (hg : PolynomiallyBounded (fun n => size (g n))) :
    PolynomiallyBounded (fun n => batchSize (g n)) :=
  hg.mono_of_le fun n => Nat.ceil_le.mpr (maximum_complexity (g n))

variable {f g : Tables} {r : ℕ → ℕ}

theorem Scale.size_transfer (hr : Scale r) (ha : ∀ᶠ n in atTop, Agreement (f n) (g n) (r n))
    (hg : PolynomiallyBounded (fun n => size (g n))) :
    PolynomiallyBounded (fun n => size (f n)) := by
  obtain ⟨e,he⟩ := hr.resolves
  apply (reconstruction_poly hg (B := fun n => n ^ e) (by fun_prop)).mono
  filter_upwards [he,ha,eventually_ge_atTop 1] with n hres hn h1
  exact size_of_agreement (pow_pos h1 _) hres (hn.mono (Nat.mul_div_le _ _))

theorem Scale.price_transfer (hr : Scale r) (ha : ∀ᶠ n in atTop, Agreement (f n) (g n) (r n))
    (hg : PolynomiallyBounded (fun n => batchSize (g n))) :
    PolynomiallyBounded (fun n => batchSize (f n)) := by
  obtain ⟨e,he⟩ := hr.resolves
  apply (reconstruction_poly hg (B := fun n => n ^ e) (by fun_prop)).mono
  filter_upwards [he,ha,eventually_ge_atTop 1] with n hres hn h1
  apply Nat.ceil_le.mpr
  exact price_of_agreement (pow_pos h1 _) hres (hn.mono (Nat.mul_div_le _ _)) (Nat.le_ceil _)

/-- One pair of families works for both measures. The easy side has
cubic size. Polynomial growth of either cost on the other side is
equivalent to the scale condition. -/
theorem exists_scale_test (r : ℕ → ℕ) :
    ∃ f g : Tables,
      (∀ n, SampleAgreement (f n) (g n) (r n)) ∧ (∀ n, size (g n) ≤ easyBudget n) ∧
      (PolynomiallyBounded (fun n => size (f n)) ↔ Scale r) ∧
      (PolynomiallyBounded (fun n => batchSize (f n)) ↔ Scale r) := by
  let m (n : ℕ) := n / (r n+1)
  have hfit (n : ℕ) : r n * m n + m n ≤ n := by
    simpa [m,Nat.add_mul] using Nat.mul_div_le n (r n+1)
  choose f g ha he hp using fun n => price_gap_at_width (hfit n)
  have hfg : Scale r → PolynomiallyBounded (fun n => size (f n)) :=
    fun hr => hr.size_transfer (g := g) (Eventually.of_forall fun n => (ha n).agreement)
      (easyBudget_poly.mono_of_le he)
  have hbf : PolynomiallyBounded (fun n => batchSize (f n)) → Scale r := by
    intro hb
    apply (classExponent_poly hb).mono_of_le
    intro n
    exact le_of_not_gt fun hu => (hp n _ hu).not_ge (Nat.le_ceil _)
  exact ⟨f,g,ha,he,⟨fun hs => hbf (batch_poly_of_size hs),hfg⟩,
    ⟨hbf,fun hr => batch_poly_of_size (hfg hr)⟩⟩

/-- Exact universal preservation of polynomial circuit size. -/
theorem size_transfer_iff (r : ℕ → ℕ) :
    (∀ f g : Tables, (∀ n, Agreement (f n) (g n) (r n)) →
      (PolynomiallyBounded (fun n => size (f n)) ↔
        PolynomiallyBounded (fun n => size (g n)))) ↔
      (fun n : ℕ => (n : ℝ) / Real.log n) =O[atTop] (fun n => (r n : ℝ)) := by
  rw [← scale_iff_bigO]
  constructor
  · intro ht
    obtain ⟨f,g,ha,he,hf,_⟩ := exists_scale_test r
    exact hf.mp ((ht f g fun n => (ha n).agreement).mpr (easyBudget_poly.mono_of_le he))
  intro hr f g ha
  exact ⟨hr.size_transfer (Eventually.of_forall fun n => (ha n).symm),
    hr.size_transfer (Eventually.of_forall ha)⟩

/-- Exact universal preservation of polynomial submodular price. -/
theorem price_transfer_iff (r : ℕ → ℕ) :
    (∀ f g : Tables, (∀ n, Agreement (f n) (g n) (r n)) →
      (PolynomiallyBounded (fun n => batchSize (f n)) ↔
        PolynomiallyBounded (fun n => batchSize (g n)))) ↔
      (fun n : ℕ => (n : ℝ) / Real.log n) =O[atTop] (fun n => (r n : ℝ)) := by
  rw [← scale_iff_bigO]
  constructor
  · intro ht
    obtain ⟨f,g,ha,he,_,hf⟩ := exists_scale_test r
    exact hf.mp ((ht f g fun n => (ha n).agreement).mpr
      (batch_poly_of_size (easyBudget_poly.mono_of_le he)))
  intro hr f g ha
  exact ⟨hr.price_transfer (Eventually.of_forall fun n => (ha n).symm),
    hr.price_transfer (Eventually.of_forall ha)⟩

end QGCT.Masking
