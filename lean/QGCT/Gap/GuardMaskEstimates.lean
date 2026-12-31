module

public import QGCT.Gap.GuardMaskQueries

/-!
# Estimating ordinary cost, price, and their difference

These bounds use only accuracy on a fixed common
reference and a family with one exceptional address.
They apply to arbitrary finite random tape spaces, all
named-slice widths and arbitrary finite batch sizes.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Scatter

open BooleanSemantics Slices
open Slices.Lift (front rear)

variable {h : Wire n} {u : Wire (n+r)} {d N : ℕ}


open QGCT.Gap.PairTests.Isolation.Xor (Observer expected yes)
variable {α Ω : Type} [Fintype Ω] {δ ε : ℝ}

def Requires (n m d : ℕ) (S : Wire (size n m d) → ℝ) (ε : ℝ) :=
  ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    ∀ (O : Ω → Observer (size n m d) d ℝ) {δ : ℝ},
    error w O S ε (reference n m d) ≤ δ →
    (∀ a : BitString n, error w O S ε (trial a m d) ≤ δ) →
    (2:ℝ)^n * (1-2*δ) ≤ expected w O (reference n m d)

theorem requires_of_separation {S : Wire (size n m d) → ℝ}
    (sep : ∀ a : BitString n, S (reference n m d) + 2*ε < S (trial a m d)) :
    Requires n m d S ε := by
  intro Ω inst w hw hw' O δ h₁ h₂
  exact estimate w hw hw' O S sep h₁ h₂

theorem complexity_queries (hn : 0 < n)
    (he : 2*ε + extra d < n + 11*(m:ℝ)) :
    Requires n m d (fun f => complexity interpretation (Cslib.Circuits.single f)) ε := by
  apply requires_of_separation
  intro a
  have hl : 4*(d:ℝ) + n + 11*m ≤ poolCost {trial a m d} := by exact_mod_cast (ordinary hn a m d).1
  have hu : (poolCost {reference n m d}:ℝ) ≤ 4*d + extra d := by exact_mod_cast easy_upper n m d
  rw [← Lift.cost_single,← Lift.cost_single]
  linarith only [hl,hu,he]

theorem price_queries (hn : 0 < n) (he : 2*ε < n + 7*(m:ℝ)) :
    Requires n m d (fun f => maximumPrice {f}) ε := by
  apply requires_of_separation
  intro a
  linarith only [he,(relative_price hn a m d).1]

theorem gap_queries (hn : 0 < n) (he : 2*ε + 4 + extra d < (m:ℝ)/2) :
    Requires n m d Xor.saving ε := by
  apply requires_of_separation
  intro a
  linarith only [he,relative_gap hn a m d]

theorem batch_queries (hn : 0 < n)
    (he : 2*ε < (N:ℝ) * (n + 7*(m:ℝ))) :
    Requires n m d (fun f => batchCost {f} N) ε := by
  apply requires_of_separation
  intro a
  have hl : (batchCost {reference n m d} N:ℝ) + N * (n + 7*(m:ℝ)) ≤
      batchCost {trial a m d} N := by exact_mod_cast (relative_batch hn a m d N).1
  linarith only [he,hl]

def discount (N : ℕ) (f : Wire n) := (N:ℝ) * poolCost {f} - batchCost {f} N

theorem batch_gap_queries (hn : 0 < n)
    (he : 2*ε + (N:ℝ)*(4+extra d) < (m:ℝ)*((N/2:ℕ):ℝ)) :
    Requires n m d (discount N) ε := by
  apply requires_of_separation
  intro a
  have hh : (batchCost {trial a m d} N:ℝ) + N*poolCost {reference n m d} + m*((N/2:ℕ):ℝ) ≤
      (N:ℝ)*poolCost {trial a m d} + batchCost {reference n m d} N + N*(4+extra d) := by
    exact_mod_cast relative_savings hn a m d N
  unfold discount
  linarith only [hh,he]

theorem gap_decision (hn : 0 < n) (he : 4 + (extra d:ℝ) < (m:ℝ)/2)
    (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (O : Ω → Observer (size n m d) d Bool)
    (low : ∀ f, Xor.saving f ≤ Xor.saving (reference n m d) → yes w O f ≤ δ)
    (high : ∀ f, Xor.saving (reference n m d) < Xor.saving f →
      Xor.saving (reference n m d) + m/2 - 4 - extra d ≤ Xor.saving f →
      1-δ ≤ yes w O f) :
    (2:ℝ)^n * (1-2*δ) ≤ expected w O (reference n m d) := by
  apply test_lower w hw O (low _ le_rfl)
  intro a
  apply high
  · linarith only [relative_gap hn a m d,he]
  linarith only [relative_gap hn a m d]

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
