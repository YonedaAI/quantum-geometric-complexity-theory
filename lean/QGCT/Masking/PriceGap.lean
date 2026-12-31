module

public import QGCT.Masking.Padding
public import QGCT.Voting.ClassSize
public import QGCT.Voting.Substitution

/-!
# A single high-price member of a large matching class

Maximizing the submodular price in a finite class avoids choosing
different hard functions at different price thresholds. This gives
one pair of sequences working simultaneously against every polynomial
budget. The construction asserts existence of truth tables, with no
uniform description of the hard sequence.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Voting QGCT.Batch Filter
open Cslib.Circuits.Boolean (interpretation)

variable {N m k : ℕ}

theorem SampleAgreement.refl (g : BooleanFunction N) (k : ℕ) : SampleAgreement g g k :=
  fun _ _ _ => ⟨Equiv.refl _,fun _ => rfl,fun _ _ => rfl⟩

/-- One maximizer works for every threshold in the counting bound. -/
theorem high_price_match {g : BooleanFunction N}
    (hc : 2 ^ (2 ^ m) ≤ {f : BooleanFunction N | SampleAgreement f g k}.ncard) :
    ∃ f : BooleanFunction N, SampleAgreement f g k ∧
      ∀ s : ℕ, classExponent N s < 2 ^ m → (s : ℝ) < maximumPrice {f} := by
  classical
  let S := {f : BooleanFunction N | SampleAgreement f g k}
  obtain ⟨f,hf,hmax⟩ := Set.exists_max_image S (fun f => maximumPrice {f}) (Set.toFinite _)
    ⟨g,SampleAgreement.refl g k⟩
  refine ⟨f,hf,fun s hs => ?_⟩
  by_contra! hn
  let T := {u : BooleanFunction N | maximumPrice {u} ≤ (s : ℝ)}
  have hst : S ⊆ T := fun u hu => (hmax u hu).trans hn
  have ht : T.ncard ≤ 2 ^ classExponent N s := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact class_card N s
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hs).not_ge
    (hc.trans ((Set.ncard_mono hst).trans ht))

/-- The conclusion includes the degenerate case `m = 0`, where the
class exponent condition is vacuous. -/
theorem price_gap_at_width (hfit : k*m+m ≤ N) :
    ∃ f g : BooleanFunction N, SampleAgreement f g k ∧
      complexity interpretation (single g) ≤ easyBudget N ∧
      ∀ s : ℕ, classExponent N s < 2 ^ m → (s : ℝ) < maximumPrice {f} := by
  by_cases hm : 0 < m
  · obtain ⟨g,hg,hc⟩ := many_padded_matches hm hfit
    obtain ⟨f,hf,he⟩ := high_price_match hc
    exact ⟨f,g,hf,hg,he⟩
  · have hm0 : m = 0 := by omega
    let g : BooleanFunction N := fun _ => false
    have hg : complexity interpretation (single g) ≤ 1 :=
      (Synthesis.const (s := inputs N) false).complexity_le
    refine ⟨g,g,SampleAgreement.refl _ _,hg.trans (by unfold easyBudget; omega),fun s hs => ?_⟩
    simp [hm0,classExponent] at hs

/-- Both lower bounds hold eventually, for every polynomial price budget.
The reference circuits satisfy a single explicit bound at every index. -/
def PriceGap (N k : ℕ → ℕ) : Prop :=
  ∃ f g : (j : ℕ) → BooleanFunction (N j),
    (∀ j, SampleAgreement (f j) (g j) (k j)) ∧
    (∀ j, complexity interpretation (single (g j)) ≤ easyBudget (N j)) ∧
    ∀ s : ℕ → ℕ, PolynomiallyBounded s → ∀ᶠ j in atTop,
      (s (N j) : ℝ) < maximumPrice {f j} ∧
        s (N j) < complexity interpretation (single (f j))

/-- A padded sequence of hidden tables produces a single sequence of
matching pairs. All growth is measured in the actual input width. -/
theorem price_gap_of_growth (N m k : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hfit : ∀ j, k j * m j + m j ≤ N j)
    (hg : ∀ d : ℕ, ∀ᶠ j in atTop, N j ^ d < 2 ^ m j) : PriceGap N k := by
  choose f g ha he hp using fun j => price_gap_at_width (hfit j)
  refine ⟨f,g,ha,he,fun s hs => ?_⟩
  obtain ⟨d,hd⟩ := classExponent_poly hs
  filter_upwards [hN.eventually hd, hg d] with j hj hgj
  have h := hp j (s (N j)) (hj.trans_lt hgj)
  exact ⟨h, Nat.cast_lt (α := ℝ) |>.mp (h.trans_le (maximum_complexity _))⟩

/-- The exact unpadded arity `k*m+m`. -/
theorem price_gap_sequence (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hg : ∀ d : ℕ, ∀ᶠ j in atTop, (k j * m j + m j) ^ d < 2 ^ m j) :
    PriceGap (fun j => k j * m j + m j) k :=
  price_gap_of_growth _ m k (tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) hm)
    (fun _ => le_rfl) hg

end QGCT.Masking
