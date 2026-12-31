module

public import QGCT.Gap.SignedPrices

/-!
# Sharp two-row profile prices with equal gate weights

The signed encoding carries over the entire batch formula, reduced
batch period, and exact budget classification. Even one encoded
parity with integral average can force a large integer gate budget.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Voting (coordinates)

variable {n m b h : ℕ} {S : Pool n}

def AttainsProfile (d : ℕ) (S : Pool n) (p : SubmodPrice n b) : Prop :=
  ProfileInvariant d p.value ∧ (p.value S : ℝ)/b = invariantRate d S

theorem signed_optimal_iff (hb : 0 < b) (S : Pool n) :
    (∃ q : SubmodPrice (n+2) b, AttainsProfile 2 (signedPool S) q) ↔
      ∃ p : SubmodPrice n b, Achieves S p := by
  simp only [AttainsProfile,signed_rate,Achieves]
  constructor
  · rintro ⟨q,hq,he⟩
    exact ⟨encodedPrice hq hb,encodedPrice_notOnly hq hb,he⟩
  rintro ⟨p,hp,he⟩
  exact ⟨readPrice hp hb,readPrice_invariant hp hb,by rw [readPrice_signed,he]⟩

theorem signed_batch_exact (F : BitString n → BitString m) (N : ℕ) :
    invariantCost 2 (signedPool (coordinates F)) N =
      N*level (decrease F) + (N*excess (decrease F)) ⌈/⌉ slots (decrease F) := by
  rw [signed_cost,markov_batch_exact]

theorem signed_rate_exact (F : BitString n → BitString m) :
    invariantRate 2 (signedPool (coordinates F)) =
      (level (decrease F) : ℝ) + (excess (decrease F) : ℝ)/slots (decrease F) := by
  rw [signed_rate,markov_rate_exact]

theorem signed_period (F : BitString n → BitString m) (N : ℕ) :
    (invariantCost 2 (signedPool (coordinates F)) N : ℝ) =
      N*invariantRate 2 (signedPool (coordinates F)) ↔ period (decrease F) ∣ N := by
  rw [signed_rate,signed_cost,inversion_period (decrease_coordinates F)]

theorem signed_budget_exact (F : BitString n → BitString m) (hb : 0 < b) :
    (∃ q : SubmodPrice (n+2) b, AttainsProfile 2 (signedPool (coordinates F)) q) ↔
      if excess (decrease F) = 0 then slots (decrease F) ≤ b+1 else slots (decrease F) ∣ b := by
  rw [signed_optimal_iff hb,markov_budget_exact F hb]

@[simp] theorem signed_singleton (f : BooleanFunction n) :
    signedPool {f} = {signedWire f} := Set.image_singleton

theorem signed_integral_gap (r b : ℕ) (hb : 0 < b) :
    (∀ N : ℕ, invariantCost 2 {signedWire (boundaryParity r)} N = N*(r+2)) ∧
    invariantRate 2 {signedWire (boundaryParity r)} = (r : ℝ)+2 ∧
    ((∃ q : SubmodPrice (4*(2^(r+1)-1)+2) b, AttainsProfile 2 {signedWire (boundaryParity r)} q)
      ↔ 2^(r+1)-1 ∣ b) := by
  simp only [← signed_singleton,signed_cost,signed_rate,signed_optimal_iff hb]
  exact integral_gap r b hb

theorem signed_power_gap (r N : ℕ) :
    profileCost 2 {signedWire (powerParity r)} = r+2 ∧
    invariantCost 2 {signedWire (powerParity r)} N = N*(r+1)+N ⌈/⌉ 2^r ∧
    invariantRate 2 {signedWire (powerParity r)} = (r+1:ℝ)+1/2^r ∧
    ((invariantCost 2 {signedWire (powerParity r)} N : ℝ) =
      N*invariantRate 2 {signedWire (powerParity r)} ↔ 2^r ∣ N) := by
  rw [← invariant_one]
  simp only [← signed_singleton,signed_cost,signed_rate]
  exact ⟨power_single r,power_batch r N,power_rate r,power_period r N⟩

end QGCT.Gap.Slices
