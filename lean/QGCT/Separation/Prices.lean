module

public import QGCT.Transfer.Circuits
public import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
public import CslibFrontier.Computability.Complexity.Classes.NP

/-!
# The nonuniform target and the uniform implication

The definitions of P, NP, P/poly and gate count are those of CSLib and
CSLib Frontier. A price on length slices is a nonuniform certificate.
We give an exact equivalence for the nonuniform goal and only a one-way
implication for the uniform goal.
-/

@[expose] public section

open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT

abbrev Prices := (n : ℕ) → Price n

noncomputable def slicePrice (p : Prices) (L : Language Bool) (n : ℕ) : ℕ :=
  (p n).value {L.slice n}

theorem price_polynomial_of_PPoly {L : Language Bool} (h : L ∈ PPolyOn encBits) (p : Prices) :
    PolynomiallyBounded (slicePrice p L) :=
  (mem_PPoly.mp (mem_PPolyOn_encBits_iff.mp h)).mono_of_le fun n =>
    (p n).circuit_bound (L.slice n)

theorem PPoly_iff_all_prices (L : Language Bool) :
    L ∈ PPolyOn encBits ↔ ∀ p : Prices, PolynomiallyBounded (slicePrice p L) := by
  refine ⟨price_polynomial_of_PPoly, fun h => ?_⟩
  rw [mem_PPolyOn_encBits_iff, mem_PPoly]
  have eq : slicePrice optimalPrice L =
      (fun n => complexity interpretation (single (L.slice n))) :=
    funext fun n => optimalPrice_singleton (L.slice n)
  rw [← eq]
  exact h optimalPrice

/-- The search objective. Existence is open. -/
def PriceSeparation : Prop :=
  ∃ (L : Language Bool) (p : Prices), L ∈ NP encBits ∧ ¬ PolynomiallyBounded (slicePrice p L)

theorem priceSeparation_iff : PriceSeparation ↔ ¬ NP encBits ⊆ PPolyOn encBits := by
  constructor
  · rintro ⟨L, p, hL, hp⟩ sub
    exact hp (price_polynomial_of_PPoly (sub hL) p)
  · intro h
    by_contra hn
    apply h
    intro L hL
    refine (PPoly_iff_all_prices L).mpr fun p => ?_
    exact by_contra fun hb => hn ⟨L, p, hL, hb⟩

theorem P_ne_NP_of_priceSeparation (h : PriceSeparation) : P encBits ≠ NP encBits := by
  intro he
  apply priceSeparation_iff.mp h
  rw [← he]
  exact P_subset_PPolyOn

theorem P_ne_NP_of_price {L : Language Bool} (hL : L ∈ NP encBits) {p : Prices}
    (hp : ¬ PolynomiallyBounded (slicePrice p L)) : P encBits ≠ NP encBits :=
  P_ne_NP_of_priceSeparation ⟨L, p, hL, hp⟩

theorem polynomial_budget {d e : ℕ → ℕ} (hd : PolynomiallyBounded d)
    (he : PolynomiallyBounded e) : PolynomiallyBounded (fun n => budget n (d n) + e n) := by
  unfold budget
  fun_prop

/-- Even the entire contextual rank profile, chosen afresh at each length, is
insufficient at polynomial height. -/
theorem polynomial_of_rank_readout (p : Prices) (L : Language Bool)
    (R : ∀ n, RankModel (BitString n))
    {d e : ℕ → ℕ} (hd : PolynomiallyBounded d) (he : PolynomiallyBounded e)
    (height : ∀ n, (R n).rank Set.univ - (R n).rank (truth (L.slice n)) ≤ d n)
    (readout : ∀ n g, truth (L.slice n) ⊆ truth g →
      (R n).profile (truth (L.slice n)) = (R n).profile (truth g) →
      (p n).value {L.slice n} ≤ (p n).value {g} + e n) :
    PolynomiallyBounded (slicePrice p L) := by
  apply (polynomial_budget hd he).mono_of_le
  intro n
  exact ((R n).price_bound (p n) (L.slice n) (e n) (readout n)).trans
    (Nat.add_le_add_right (budget_mono n (height n)) _)

/-- The errors need not stay uniformly away from 1/2. Only the rank
deficit, which can be much smaller than the Hilbert dimension, is charged. -/
theorem polynomial_of_projective_readout
    {𝕜 : Type*} [RCLike 𝕜] {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace 𝕜 (H n)] [∀ n, FiniteDimensional 𝕜 (H n)]
    (p : Prices) (L : Language Bool) {δ : ℕ → ℝ}
    (M : ∀ n, ProjectiveLift (BitString n) 𝕜 (H n) (δ n)) (hδ : ∀ n, δ n < 1 / 2)
    {d e : ℕ → ℕ} (hd : PolynomiallyBounded d) (he : PolynomiallyBounded e)
    (height : ∀ n, (M n).rank Set.univ - (M n).rank (truth (L.slice n)) ≤ d n)
    (readout : ∀ n g, truth (L.slice n) ⊆ truth g → (M n).indistinguishable (L.slice n) g →
      (p n).value {L.slice n} ≤ (p n).value {g} + e n) :
    PolynomiallyBounded (slicePrice p L) := by
  apply (polynomial_budget hd he).mono_of_le
  intro n
  exact ((M n).price_bound (hδ n) (p n) (L.slice n) (e n) (readout n)).trans
    (Nat.add_le_add_right (budget_mono n (height n)) _)

end QGCT
