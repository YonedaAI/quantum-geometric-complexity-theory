module

public import QGCT.Masking.QueryCycleGame

/-!
# Single-probe lower bounds for every power of the raw sign moments

If no sparse correlation contraction separates a target from the
entire class of bounded-size or bounded-price tables, every XOR row
has small cost. Integrating the resulting coordinate differences
recovers the target exactly with polynomial overhead.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting
open scoped Classical

namespace Coherent.Cycles

variable {n c q k B D s : ℕ} {x : BooleanFunction n}

def paid (n c B s : ℕ) := 1+n*(2*reconstruction n B (1+c*(n+s+4))+10)

def GateProbe (c k B D s : ℕ) (x : BooleanFunction n) :=
  Wins (Table.circuits n s) x c k D (length n c B (circuitBits n s))

def PriceProbe (c k B D s : ℕ) (x : BooleanFunction n) :=
  Wins (Table.prices n s) x c k D (length n c B (classExponent n s))

theorem GateProbe.lower (h : GateProbe c k B D s x) (hD : 0 < D) : s < size x :=
  lt_of_not_ge fun hh => Wins.out h hD ((Table.in_circuits _).mpr hh)

theorem PriceProbe.lower (h : PriceProbe c k B D s x) (hD : 0 < D) : s < batchSize x :=
  Nat.lt_ceil.mpr (lt_of_not_ge fun hh => Wins.out h hD ((Table.in_prices _).mpr hh))

theorem gate_for {r : ℕ} (hB : 0 < B) (hc : 0 < r) (hk : 0 < k) (hD : 0 < D)
    (h : D * 2^(n*c) ≤ B^(2*k)) (hx : paid n c B s < size x) :
    WinsFor (Table.circuits n s) x r c k D (length n c B (circuitBits n s)) := by
  have ht (g) (hg : g ∈ Table.circuits n s) (a) : Small (1+c*(n+s+4)) (row g c a) :=
    (row_bounds _ _).1 ((Table.in_circuits _).mp hg)
  rcases alternativeFor r (Table.circuits_card ..) hB hk hD h ht x with he|he
  · exfalso
    apply hx.not_ge
    apply gate_rows hc
    intro a
    obtain ⟨v,hv⟩ := he a
    rw [← hv]
    exact ensemble_bound v
  exact he

theorem price_for {r : ℕ} (hB : 0 < B) (hc : 0 < r) (hk : 0 < k) (hD : 0 < D)
    (h : D * 2^(n*c) ≤ B^(2*k)) (hx : paid n c B s < batchSize x) :
    WinsFor (Table.prices n s) x r c k D (length n c B (classExponent n s)) := by
  have ht (g) (hg : g ∈ Table.prices n s) (a) : Cheap (1+c*(n+s+4)) (row g c a) := by
    unfold Cheap
    push_cast
    exact (row_bounds (s := s) g a).2 ((Table.in_prices _).mp hg)
  rcases alternativeFor r (Table.prices_card ..) hB hk hD h ht x with he|he
  · exfalso
    apply hx.not_ge
    apply price_rows hc
    intro a
    obtain ⟨v,hv⟩ := he a
    rw [← hv]
    exact batch_ensemble v
  exact he

theorem gate_probe (hB : 0 < B) (hc : 0 < c) (hk : 0 < k) (hD : 0 < D)
    (h : D * 2^(n*c) ≤ B^(2*k)) (hx : paid n c B s < size x) :
    GateProbe c k B D s x :=
  gate_for hB hc hk hD h hx

theorem price_probe (hB : 0 < B) (hc : 0 < c) (hk : 0 < k) (hD : 0 < D)
    (h : D * 2^(n*c) ≤ B^(2*k)) (hx : paid n c B s < batchSize x) :
    PriceProbe c k B D s x :=
  price_for hB hc hk hD h hx

theorem paid_poly {c B s : ℕ → ℕ} (hc : PolynomiallyBounded c) (hB : PolynomiallyBounded B)
    (hs : PolynomiallyBounded s) : PolynomiallyBounded (fun n => paid n (c n) (B n) (s n)) := by
  have hr := reconstruction_poly
    (s := fun n => 1+c n*(n+s n+4)) (by fun_prop) hB
  unfold paid
  fun_prop

theorem lengths_poly {c B s : ℕ → ℕ} (hc : PolynomiallyBounded c) (hB : PolynomiallyBounded B)
    (hs : PolynomiallyBounded s) :
    PolynomiallyBounded (fun n => length n (c n) (B n) (circuitBits n (s n))) ∧
    PolynomiallyBounded (fun n => length n (c n) (B n) (classExponent n (s n))) := by
  have ht := circuitBits_poly hs
  have hp := classExponent_poly hs
  unfold length Game.samples
  constructor <;> fun_prop

end Coherent.Cycles

end QGCT.Masking
