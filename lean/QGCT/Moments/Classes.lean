module

public import QGCT.Moments.Batch
public import QGCT.Separation.Verifier

/-!
# A moment criterion for polynomial size

At n bits we use twice the least integer k with
(n+2)^(2k) ≥ 2^(n+1). For every polynomial size budget a polynomial
number of test rows suffices. The comparison functions know the target
probe. No efficiency of evaluating the tensor contraction is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Voting QGCT.Masking QGCT.Batch
open Filter

namespace QGCT.Moments

def halfOrder (n : ℕ) := Nat.clog ((n+2)^2) (2^(n+1))

theorem order_iff (n k : ℕ) : halfOrder n ≤ k ↔ Resolves n (n+2) k := by
  unfold halfOrder Resolves
  rw [Nat.clog_le_iff_le_pow (show 1 < (n+2)^2 from lt_of_lt_of_le (by omega : 1 < n+2) (Nat.le_self_pow (by decide) _)), pow_mul]

theorem resolves (n : ℕ) : Resolves n (n+2) (halfOrder n) := (order_iff _ _).mp le_rfl

theorem order_bound (n : ℕ) : halfOrder n ≤ n+1 := by
  rw [order_iff, Resolves, pow_mul]
  exact Nat.pow_le_pow_left ((show 2 ≤ n+2 by omega).trans (Nat.le_self_pow (by decide) _)) _

theorem reconstruction_poly {s B : ℕ → ℕ}
    (hs : PolynomiallyBounded s) (hb : PolynomiallyBounded B) :
    PolynomiallyBounded (fun n => reconstruction n (B n) (s n)) := by
  have h : PolynomiallyBounded (fun n => Game.samples (B n) n * (s n+n+1) +
      (9*Game.samples (B n) n+1)) := by
    unfold Game.samples; fun_prop
  exact h.mono_of_le fun n => Nat.add_le_add le_rfl
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)

theorem circuitBits_poly {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    PolynomiallyBounded (fun n => circuitBits n (s n)) := by
  have ht : PolynomiallyBounded (fun n => Nat.clog 2 (n+s n+1)) := by
    have h : PolynomiallyBounded (fun n => n+s n+1) := by fun_prop
    exact h.mono_of_le fun n => Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  simp only [circuitBits]
  fun_prop

theorem circuit_test_length {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    PolynomiallyBounded (fun n => tests n (n+2) (circuitBits n (s n))) := by
  have ht := circuitBits_poly hs
  unfold tests Game.samples
  fun_prop

theorem batch_test_length {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    PolynomiallyBounded (fun n => tests n (n+2) (classExponent n (s n))) := by
  have ht := classExponent_poly hs
  unfold tests Game.samples
  fun_prop

abbrev Tables := (n : ℕ) → BooleanFunction n

def CircuitObstruction (F : Tables) : Prop :=
  ∀ d t : ℕ, ∃ n ≥ t, CircuitTest (n+2) (halfOrder n) (n^d) (F n)

def BatchObstruction (F : Tables) : Prop :=
  ∀ d t : ℕ, ∃ n ≥ t, BatchTest (n+2) (halfOrder n) (n^d) (F n)

def batchSize {n : ℕ} (f : BooleanFunction n) := ⌈maximumPrice {f}⌉₊

/-- This part is purely about growth of integer bounds. -/
theorem obstruction_iff (c : ℕ → ℕ) (A : ℕ → ℕ → Prop)
    (lo : ∀ n s, A n s → s < c n)
    (hi : ∀ n s, reconstruction n (n+2) s < c n → A n s) :
    (∀ d t : ℕ, ∃ n ≥ t, A n (n^d)) ↔ ¬ PolynomiallyBounded c := by
  constructor
  · rintro h ⟨d,hd⟩
    obtain ⟨t,ht⟩ := eventually_atTop.mp hd
    obtain ⟨n,hn,ha⟩ := h d t
    exact (lo n _ ha).not_ge (ht n hn)
  · intro hc d t
    by_contra! h
    apply hc
    apply (reconstruction_poly (s := fun n => n^d) (B := fun n => n+2)
      (by fun_prop) (by fun_prop)).mono
    filter_upwards [eventually_ge_atTop t] with n hn
    exact le_of_not_gt fun h' => h n hn (hi n _ h')

theorem circuit_obstruction (F : Tables) :
    CircuitObstruction F ↔ ¬ PolynomiallyBounded (fun n => size (F n)) :=
  obstruction_iff _ (fun n s => CircuitTest (n+2) (halfOrder n) s (F n))
    (fun _ _ h => h.lower)
    (fun n _ h => circuit_converse (Nat.succ_pos _) (resolves n) h)

theorem batch_obstruction (F : Tables) :
    BatchObstruction F ↔ ¬ PolynomiallyBounded (fun n => batchSize (F n)) :=
  obstruction_iff _ (fun n s => BatchTest (n+2) (halfOrder n) s (F n))
    (fun _ _ h => Nat.lt_ceil.mpr h.lower)
    (fun n _ h => batch_converse (Nat.succ_pos _) (resolves n) (Nat.lt_ceil.mp h))

theorem BatchObstruction.circuit {F : Tables} (h : BatchObstruction F) : CircuitObstruction F := by
  rw [circuit_obstruction]
  intro hp
  exact (batch_obstruction F).mp h (hp.mono_of_le fun n =>
    Nat.ceil_le.mpr (maximum_complexity (F n)))

theorem language_criterion (L : Language Bool) :
    CircuitObstruction L.slice ↔ L ∉ PPolyOn encBits := by
  rw [circuit_obstruction, mem_PPolyOn_encBits_iff, mem_PPoly]
  rfl

theorem np_criterion :
    (¬ NP encBits ⊆ PPolyOn encBits) ↔
      ∃ D : Description, CircuitObstruction D.language.slice := by
  simp_rw [language_criterion]
  constructor
  · intro h
    obtain ⟨L,hL,he⟩ := Set.not_subset.mp h
    obtain ⟨D,rfl⟩ := (Description.mem_NP_iff L).mp hL
    exact ⟨D,he⟩
  rintro ⟨D,hD⟩ sub
  exact hD (sub D.in_NP)

theorem implies_separation {D : Description} (h : CircuitObstruction D.language.slice) :
    P encBits ≠ NP encBits := by
  intro he
  apply np_criterion.mpr ⟨D,h⟩
  rw [← he]
  exact P_subset_PPolyOn

end QGCT.Moments
