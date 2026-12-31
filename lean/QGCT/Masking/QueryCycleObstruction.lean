module

public import QGCT.Masking.QueryCycleRecovery

/-!
# Complete obstruction families from all positive cycle counts

The local order is polynomial in the address width and the chosen
resource budget. These statements concern ranks of potentially
exponential matrices and make no evaluation efficiency claim.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Complexity Cslib.Encoding QGCT.Moments QGCT.Voting Filter
open scoped Classical

namespace Coherent.Cycles

variable {c : ℕ}

def Obstructs (A : ℕ → ℕ → Prop) := ∀ d t : ℕ, ∃ n ≥ t, A n (n^d)

def gateOrder (n c s : ℕ) := resolution n c (circuitBits n s)

def priceOrder (n c s : ℕ) := resolution n c (classExponent n s)

theorem orders_poly {s : ℕ → ℕ} (hs : PolynomiallyBounded s) (c : ℕ) :
    PolynomiallyBounded (fun n => gateOrder n c (s n)) ∧
    PolynomiallyBounded (fun n => priceOrder n c (s n)) := by
  have := circuitBits_poly hs
  have := classExponent_poly hs
  unfold gateOrder priceOrder resolution
  constructor <;> fun_prop

theorem obstruction (c : ℕ) (f : ℕ → ℕ) (A : ℕ → ℕ → Prop)
    (lo : ∀ n s, A n s → s < f n)
    (hi : ∀ n s, ¬ A n s → f n ≤ bound n c s) :
    Obstructs A ↔ ¬ PolynomiallyBounded f := by
  constructor
  · rintro h ⟨d,hd⟩
    obtain ⟨t,ht⟩ := eventually_atTop.mp hd
    obtain ⟨n,hn,ha⟩ := h d t
    exact (lo n _ ha).not_ge (ht n hn)
  intro h d t
  by_contra! hh
  have hv : PolynomiallyBounded (fun n => bound n c (n^d)) := by unfold bound; fun_prop
  apply h
  apply hv.mono
  filter_upwards [eventually_ge_atTop t] with n hn
  exact hi n _ (hh n hn)

theorem circuit (hc : 0 < c) (x : Tables) :
    Obstructs (fun n s => Gains (Table.circuits n s) c (gateOrder n c s) (x n)) ↔
      ¬ PolynomiallyBounded (fun n => size (x n)) :=
  obstruction c _ _ (fun _ _ => Gains.gate_lower) (fun _ _ => gate hc le_rfl)

theorem batch (hc : 0 < c) (x : Tables) :
    Obstructs (fun n s => Gains (Table.prices n s) c (priceOrder n c s) (x n)) ↔
      ¬ PolynomiallyBounded (fun n => batchSize (x n)) :=
  obstruction c _ _ (fun _ _ => Gains.price_lower) (fun _ _ => price hc le_rfl)

theorem language (hc : 0 < c) (L : Language Bool) :
    Obstructs (fun n s => Gains (Table.circuits n s) c (gateOrder n c s) (L.slice n)) ↔
      L ∉ Circuits.Boolean.PPolyOn encBits := by
  rw [circuit hc,← circuit_obstruction,language_criterion]

end Coherent.Cycles

end QGCT.Masking
