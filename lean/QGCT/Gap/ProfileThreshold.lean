module

public import QGCT.Gap.ProfilePolynomial
public import QGCT.Gap.SliceSeparation
public import QGCT.Moments.Classes

/-!
# The sharp threshold for ordinary profile prices

For arbitrary, possibly irregular schedules, the profile price recognizes
polynomial circuit size on all families precisely when 2^D eventually
dominates every polynomial. Below this threshold the counterexample has
non-polynomial maximal submodular price as well.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Filter QGCT.Moments QGCT.Balance Cslib.Complexity Cslib.Encoding

variable {n : ℕ} {D : ℕ → ℕ}

theorem hard_at (hn : 39 ≤ n) :
    ∃ f : BooleanFunction n, 2^(n/3) ≤ batchSize f := by
  obtain ⟨p,f,hf⟩ := large_example (show 10 ≤ n by omega)
  have hw := Nat.mul_le_mul_right (Balance.budget n) (width_exp hn)
  rw [Nat.mul_assoc] at hw
  have hm : (2 : ℝ)^(n/3) ≤ maximumPrice {f} := by
    apply le_trans _ (price_le_maximum p (budget_pos _) {f})
    rw [le_div_iff₀ (Nat.cast_pos.mpr (budget_pos _))]
    exact_mod_cast (show 2^(n/3)*Balance.budget n ≤ p.value {f} by omega)
  exact ⟨f,by exact_mod_cast hm.trans (Nat.le_ceil _)⟩

theorem hard_on (P : ℕ → Prop) :
    ∃ F : Functions,
      (∀ n ≥ 39, P n → 2^(n/3) ≤ batchSize (F n)) ∧
      (∀ n, ¬ P n → complexity interpretation (single (F n)) ≤ 1) := by
  have hh (n : ℕ) : ∃ f : BooleanFunction n,
      (39 ≤ n → P n → 2^(n/3) ≤ batchSize f) ∧
      (¬ P n → complexity interpretation (single f) ≤ 1) := by
    by_cases h : 39 ≤ n ∧ P n
    · obtain ⟨f,hf⟩ := hard_at h.1
      exact ⟨f,fun _ _ => hf,fun hn => False.elim (hn h.2)⟩
    exact ⟨fun _ => false,fun hn hp => False.elim (h ⟨hn,hp⟩),
      fun _ => (Synthesis.const false).complexity_le⟩
  choose F hf using hh
  exact ⟨F,fun n => (hf n).1,fun n => (hf n).2⟩

theorem threshold_failure (h : ¬ SuperPolynomial (fun n => 2^D n)) :
    ∃ F : Functions, (PolynomiallyBounded fun n => profileCost (D n) {F n}) ∧
      BatchObstruction F := by
  unfold SuperPolynomial at h
  obtain ⟨k,hk⟩ := not_forall.mp h
  obtain ⟨F,hl,hu⟩ := hard_on fun n => 2^D n < n^k
  refine ⟨F,(profile_poly_iff F D).mpr ⟨k,?_⟩,(batch_obstruction F).mpr ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    by_cases he : 2^D n < n^k
    · exact (min_le_right _ _).trans he.le
    exact (min_le_left _ _).trans ((hu n he).trans (Nat.pow_pos hn))
  intro hp
  apply hk
  filter_upwards [hp.eventually_lt_two_pow_div (show 0 < 3 by decide),
    eventually_ge_atTop 39] with n hh hn
  exact le_of_not_gt fun he => hh.not_ge (hl n hn he)

theorem circuit_criterion (F : Functions) (h : SuperPolynomial fun n => 2^D n) :
    CircuitObstruction F ↔ ¬ PolynomiallyBounded (fun n => profileCost (D n) {F n}) :=
  (circuit_obstruction F).trans (profile_superlog_iff F h).not.symm

theorem language_criterion (L : Language Bool) (h : SuperPolynomial fun n => 2^D n) :
    (PolynomiallyBounded fun n => profileCost (D n) {L.slice n}) ↔ L ∈ PPolyOn encBits := by
  apply not_iff_not.mp
  exact (circuit_criterion L.slice h).symm.trans (Moments.language_criterion L)

theorem threshold (D : ℕ → ℕ) :
    SuperPolynomial (fun n => 2^D n) ↔
      ∀ F : Functions, (PolynomiallyBounded fun n => profileCost (D n) {F n}) →
        PolynomiallyBounded (fun n => complexity interpretation (single (F n))) := by
  refine ⟨fun h F => (profile_superlog_iff F h).mp,?_⟩
  intro h
  by_contra hd
  obtain ⟨F,hp,hb⟩ := threshold_failure hd
  exact (circuit_obstruction F).mp hb.circuit (h F hp)

theorem batch_threshold (D : ℕ → ℕ) :
    SuperPolynomial (fun n => 2^D n) ↔
      ∀ F : Functions, (PolynomiallyBounded fun n => profileCost (D n) {F n}) →
        PolynomiallyBounded (fun n => batchSize (F n)) := by
  refine ⟨fun h F hp => ((threshold D).mp h F hp).mono_of_le
    (fun n => Nat.ceil_le.mpr (Voting.maximum_complexity (F n))),?_⟩
  intro h
  by_contra hd
  obtain ⟨F,hp,hb⟩ := threshold_failure hd
  exact (batch_obstruction F).mp hb (h F hp)

end QGCT.Gap.Slices
