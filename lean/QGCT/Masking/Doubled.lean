module

public import QGCT.Masking.OddGap
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# The doubled-order obstruction with a quadratic reference circuit

The same widths that admit the original order now admit twice that
order, with a full involution for each sample. One pair of families
works against all polynomial budgets.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Voting QGCT.Batch Filter Asymptotics
open Cslib.Circuits.Boolean (interpretation)

def quadraticBudget (n : ℕ) := 1 + n*(15*n+7)

theorem quadraticBudget_poly : PolynomiallyBounded quadraticBudget := by
  unfold quadraticBudget
  fun_prop

theorem oddCost_le_quadraticBudget {n m k : ℕ} (hfit : k*m+m ≤ n) :
    oddCost m k ≤ quadraticBudget n := by
  have hm : m ≤ n := by omega
  unfold oddCost quadraticBudget
  gcongr

theorem doubled_gap_of_growth (N m k : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hfit : ∀ j, k j * m j + m j ≤ N j)
    (hg : ∀ d : ℕ, ∀ᶠ j in atTop, N j ^ d < 2 ^ m j) :
    ∃ f g : (j : ℕ) → BooleanFunction (N j),
      (∀ j, SampleAgreement (f j) (g j) (2*k j)) ∧
      (∀ j, complexity interpretation (single (g j)) ≤ oddCost (m j) (k j)) ∧
      (∀ᶠ j in atTop, 2^(m j)/(4*m j) ≤ complexity interpretation (single (f j))) ∧
      ∀ s : ℕ → ℕ, PolynomiallyBounded s → ∀ᶠ j in atTop,
        (s (N j) : ℝ) < maximumPrice {f j} ∧
        s (N j) < complexity interpretation (single (f j)) := by
  have hw (j : ℕ) : ∃ f g : BooleanFunction (N j), SampleAgreement f g (2*k j) ∧
      complexity interpretation (single g) ≤ oddCost (m j) (k j) ∧
      (8 ≤ m j → 2^(m j)/(4*m j) ≤ complexity interpretation (single f) ∧
        ∀ s : ℕ, classExponent (N j) s < 2^(m j)-2 → (s : ℝ) < maximumPrice {f}) := by
    by_cases hm : 8 ≤ m j
    · obtain ⟨f,g,ha,he,hc,hp⟩ := odd_gap hm (hfit j)
      exact ⟨f,g,ha,he,fun _ => ⟨hc,hp⟩⟩
    let g : BooleanFunction (N j) := fun _ => false
    have he : complexity interpretation (single g) ≤ 1 :=
      (Synthesis.const (s := inputs (N j)) false).complexity_le
    exact ⟨g,g,SampleAgreement.refl _ _,he.trans (by unfold oddCost; omega),
      fun h => False.elim (hm h)⟩
  choose f g ha he hp using hw
  have hm : ∀ᶠ j in atTop, 8 ≤ m j := by
    filter_upwards [hN.eventually (eventually_ge_atTop (2^8)),hg 1] with j hj h1
    rw [pow_one] at h1
    exact ((pow_lt_pow_iff_right₀ (by decide : 1 < 2)).mp (hj.trans_lt h1)).le
  refine ⟨f,g,ha,he,hm.mono (fun j hj => (hp j hj).1),fun s hs => ?_⟩
  have hb : PolynomiallyBounded (fun n => classExponent n (s n) + 2) := by
    have hc := classExponent_poly hs
    fun_prop
  obtain ⟨d,hd⟩ := hb
  filter_upwards [hm,hN.eventually hd,hg d] with j hj h1 h2
  have hu : classExponent (N j) (s (N j)) + 2 < 2^m j := h1.trans_lt h2
  have h := (hp j hj).2 (s (N j)) (by omega)
  exact ⟨h, Nat.cast_lt (α := ℝ) |>.mp (h.trans_le (maximum_complexity _))⟩

theorem doubled_gap_of_littleO (k : ℕ → ℕ)
    (hk : (fun n => (k n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) / Real.log n)) :
    ∃ f g : (n : ℕ) → BooleanFunction n,
      (∀ n, SampleAgreement (f n) (g n) (2*k n)) ∧
      (∀ n, complexity interpretation (single (g n)) ≤ quadraticBudget n) ∧
      ∀ s : ℕ → ℕ, PolynomiallyBounded s → ∀ᶠ n in atTop,
        (s n : ℝ) < maximumPrice {f n} ∧ s n < complexity interpretation (single (f n)) := by
  obtain ⟨m,hfit,hg⟩ := (littleO_iff_fits k).mp hk
  obtain ⟨f,g,ha,he,_,hp⟩ := doubled_gap_of_growth id m k tendsto_id hfit hg
  exact ⟨f,g,ha,fun n => (he n).trans (oddCost_le_quadraticBudget (hfit n)),hp⟩

end QGCT.Masking
