module

public import QGCT.Masking.QueryCircuitScale
public import QGCT.Masking.QuerySharpProfile

/-!
# Achieving the circuit threshold with one experiment

The lower bound applies to every nonempty one-sided promise outside
the stated budget. The upper bound gives exact rejection for the
entire translation cloud and exponentially small mean loss over all
tables. Its positive support is read by a finite menu of binary
network prices on Gram matrices made of signed translated moments.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.TensorPricing Filter
open scoped Classical

namespace Coherent.Table

open Witness

variable {P : Type*} [PseudoMetricSpace P] {a b : P}
    {n s q c : ℕ} {F : Finset (BooleanFunction n)}

structure Resolving (a b : P) (F : Finset (BooleanFunction n)) (q c : ℕ) : Prop where
  physical : Saves a b F q c
  test : ∃ E : Experiment n q,
    (∀ f ∈ cloud F, E.accept f = 0) ∧
    (∀ f, 0 < E.accept f ↔ Exposed (t := q) a b (Recovery.distinct n (2*q)) F f) ∧
    (2:ℝ)^c * (∑ f, (1-E.accept f)) ≤ Fintype.card (BooleanFunction n)

theorem resolving (hab : 0 < dist a b) (hF : F.Nonempty)
    (h : 2^c * (matrix F q).rank ≤ #(masks n q)) : Resolving a b F q c := by
  obtain ⟨E,he,hh⟩ := universal F q
  have hp : (0:ℝ) < #(masks n q) := Nat.cast_pos.mpr
    (card_pos.mpr ⟨∅,by simp [masks]⟩)
  refine ⟨saves_of_rank a b hF h,E,?_,fun f =>
    (he f).trans (exposed_iff hab _).symm,?_⟩
  · intro f hf
    exact (le_of_not_gt fun hf' => (gram_criterion.mpr ((he f).mp hf')).out hf).antisymm
      (E.range f).1
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm,hh,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem sharp (hab : 0 < dist a b) {S : ℕ → ℕ} (hs : PolynomiallyBounded S)
    (hl : ∀ᶠ n in atTop, 6*n ≤ S n) :
    ∃ C : ℕ, ∀ᶠ n in atTop,
      (∀ q (E : Experiment n q), (∃ f, 0 < E.accept f) →
        (∀ g, size g ≤ S n → E.accept g = 0) → lowBudget n (S n) < q) ∧
      (∀ q, C * lowBudget n (S n) ≤ q →
        Resolving a b (circuits n (S n)) q (circuitBits n (S n))) := by
  obtain ⟨C,hC⟩ := resolution hs hl
  refine ⟨C,?_⟩
  filter_upwards [hC,eventually_ge_atTop 16,hl] with n hn hu hl'
  refine ⟨fun _ E => lower hu hl' E, fun q hq =>
    resolving hab (nonempty_classes (.inl (by omega))).1 (hn.2.2 q hq)⟩

end Coherent.Table

end QGCT.Masking
