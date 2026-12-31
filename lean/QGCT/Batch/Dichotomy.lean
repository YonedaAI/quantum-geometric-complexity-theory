module

public import QGCT.Batch.Simulation

/-!
# A necessary structure for superpolynomial savings

Every saving beyond `r + (k+1)d` forces more than `k` sequentially
separated internal conflicts. This holds after discounting any `r` gate
outputs, even if they are chosen with knowledge of the entire run.

The asymptotic statement quantifies over irreducible systems. It does
not assert that a large separated family alone ensures a batch saving.
-/

@[expose] public section

noncomputable section

namespace QGCT.Batch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n d k r a N c : ℕ} {R : Rules (Pool n)} {t x : BooleanFunction n}
  {E X : Pool n}

/-- Below an average of two gates there can be no nontrivial saving. -/
theorem two_gate_floor (hr : R ⊆ rules n)
    (u : Run R (N • {∅}) (N • {{t}}) c) (ht : 2 ≤ complexity interpretation (single t)) :
    2 * N ≤ c := by
  by_contra! hl
  have hn : 0 < N := by omega
  obtain ⟨X, U, hu, hv⟩ := Chain.finish (E := ∅) (d := 1) le_rfl hr hn u .nil
  have hw : 1*c/N < 2 := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
  have h₁ := hu.size
  have h₂ := hu.lower
  have h₃ := Nat.mul_le_mul_left X.ncard (show 1*c/N ≤ 1 by omega)
  rw [Set.ncard_empty] at h₁ h₂
  have hx : X = ∅ := (Set.ncard_eq_zero).mp (by omega)
  have he := hu.joint hv
  simp [hx] at he hw
  rw [← singleton_cost_one, batchCost_one] at ht
  omega

theorem cost_ge_pools (hr : R ⊆ rules n)
    (u : Run R (N • {∅}) (N • {{t}}) c) (ht : 0 < complexity interpretation (single t)) :
    N ≤ c := by
  have hn : ¬ ({t} : Pool n) ⊆ inputs n := by
    intro h
    have he := (optimalPrice n).mono h
    rw [optimalPrice_singleton, (optimalPrice n).free] at he
    exact ht.not_ge he
  have hu := price_le_batch (unitPrice n) Nat.one_pos {t} N
  simp only [unitPrice, ite_eq_right hn, Nat.mul_one] at hu
  exact hu.trans (batchCost_le (produces_iff.mpr (u.mono hr)))

/-- This test applies to a specific restricted rule system, regardless of
whether its strict saving is witnessed at one or many batch sizes. -/
theorem Saves.many (h : Saves R t a) (hr : R ⊆ rules n) (hd : 1 ≤ d)
    (ha : r + (k + 1) * d ≤ a) (he : E.ncard ≤ r) :
    ∃ X, Separated R t E d X ∧ k < X.ncard := by
  obtain ⟨N, c, u, hs⟩ := h
  have ht : 0 < complexity interpretation (single t) := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at hs
    omega
  have hn := cost_ge_pools hr u ht
  obtain ⟨X, hx, hu⟩ := u.simulate E hd hr
  refine ⟨X, hx, lt_of_not_ge fun hk => hs.not_ge (hu.trans ?_)⟩
  have hm : E.ncard + (X.ncard + 1) * d ≤ a :=
    (Nat.add_le_add he (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _))).trans ha
  apply le_trans _ (Nat.mul_le_mul_right c hm)
  rw [Nat.add_mul E.ncard, Nat.mul_comm E.ncard]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _

/-- A bound on the size of a separated family gives a simulation bound
for the entire restricted rule system. -/
theorem no_saving_of_small (hr : R ⊆ rules n) (hd : 1 ≤ d) (he : E.ncard ≤ r)
    (h : ∀ X, Separated R t E d X → X.ncard ≤ k) :
    ¬ Saves R t (r + (k + 1) * d) := by
  intro hs
  obtain ⟨X, hx, hu⟩ := hs.many hr hd le_rfl he
  exact hu.not_ge (h X hx)

/-- Every selected function is a distinct hard internal function with
at least two incomparable one-gate producer contexts. -/
theorem Separated.internal (h : Separated R t E d X) (hr : R ⊆ rules n)
    (hd : 1 ≤ d) (hx : x ∈ X) :
    x ≠ t ∧ d < complexity interpretation (single x) ∧
      ∃ S T, Adds R x S ∧ Adds R x T ∧ ¬ S ⊆ T ∧ ¬ T ⊆ S ∧
        CheapFrom S x 1 ∧ CheapFrom T x 1 := by
  obtain ⟨he, hc⟩ := conflicts_empty.mp (conflicts_anti (Set.empty_subset E) (h.subset hx))
  exact ⟨he, hc.hard, hc.incomparable hd hr⟩

/-- Simultaneously choose arbitrary polynomial scales for the discount,
the internal cost threshold, and the number of separated conflicts. -/
theorem not_polynomial_iff_many :
    ¬ PolynomialDistortion ↔ ∀ e j l m : ℕ, ∃ n ≥ m, ∃ (t : BooleanFunction n)
      (R : Rules (Pool n)), Core R t (n^(e+j+l+1)) ∧
        ∀ E : Pool n, E.ncard ≤ n^l → ∃ X, Separated R t E (n^e) X ∧ n^j < X.ncard := by
  rw [polynomial_iff_eventual]
  push Not
  constructor
  · intro h e j l m
    obtain ⟨n, hn, t, ht⟩ := h (e+j+l+1) (max m 3)
    obtain ⟨R, hr⟩ := no_factor_iff_core.mp ht
    have hn' : 0 < n := by omega
    have h₁ := Nat.pow_le_pow_right hn' (show l ≤ e+j+l by omega)
    have h₂ := Nat.pow_le_pow_right hn' (show e ≤ e+j+l by omega)
    have h₃ := Nat.pow_le_pow_right hn' (show j+e ≤ e+j+l by omega)
    have ha : n^l + (n^j + 1) * n^e ≤ n^(e+j+l+1) := by
      rw [Nat.add_mul, Nat.one_mul, ← pow_add, pow_succ]
      exact le_trans (by omega : _ ≤ n^(e+j+l) * 3) (Nat.mul_le_mul_left _ (by omega))
    exact ⟨n, by omega, t, R, hr, fun _ he => hr.saving.many hr.allowed (Nat.pow_pos hn') ha he⟩
  · intro h e m
    obtain ⟨n, hn, t, R, hr, _⟩ := h e 0 0 (max m 1)
    exact ⟨n, by omega, t, fun hu => no_factor_iff_core.mpr ⟨R, hr⟩
      (hu.mono (Nat.pow_le_pow_right (by omega) (by omega)))⟩

end QGCT.Batch
