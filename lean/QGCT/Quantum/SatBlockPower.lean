module

public import QGCT.Quantum.SatBlockRealization

/-!
# Choosing a dyadic block width with controlled overhead
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBlock

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L k m d g p b s : ℕ} {e : BitString n → BitString L}
    {f h : BooleanFunction n} {η : ℕ → ℕ}
    {S T : Set (BooleanFunction n)} {A B : Finset (Fin n)} {R : List (BooleanFunction n)}
    {P : Program signature L m} {w : Wire L m}

variable {r c N H : ℕ} {a : Fin n → Fin L}

lemma Dyadic.pos (h : Dyadic b) : 0 < b := by
  obtain ⟨i,rfl⟩ := h
  positivity

lemma Dyadic.mul (ha : Dyadic b) (hb : Dyadic m) : Dyadic (b*m) := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨i+j,(pow_add _ _ _).symm⟩

/-- The least dyadic width for a given cost exponent. -/
theorem cover (hr : 0 < r) (hN : r ≤ N) (hk : 1 ≤ k) :
    ∃ b, Dyadic b ∧ N ≤ r*b^k ∧ r*b^k ≤ 2^k*N ∧
      ∀ c, Dyadic c → N ≤ r*c^k → b ≤ c := by
  have hh : ∃ i : ℕ, N ≤ r*(2^i)^k := by
    refine ⟨N,le_trans (Nat.lt_two_pow_self).le ?_⟩
    exact (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ hr)
  refine ⟨2^Nat.find hh,⟨_,rfl⟩,Nat.find_spec hh,?_,?_⟩
  · generalize he : Nat.find hh = i
    cases i with
    | zero =>
      rw [pow_zero,one_pow,mul_one]
      exact hN.trans (Nat.le_mul_of_pos_left _ (by positivity))
    | succ i =>
      have hu := (not_le.mp (Nat.find_min hh (show i < Nat.find hh by omega))).le
      rw [pow_succ 2 i,mul_pow]
      exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left (2^k) hu)
  rintro _ ⟨i,rfl⟩ hi
  exact Nat.pow_le_pow_right (by norm_num) (Nat.find_min' hh hi)


end QGCT.Quantum.SatBlock
