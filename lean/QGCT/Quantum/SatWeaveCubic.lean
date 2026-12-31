module

public import QGCT.Quantum.SatWeaveThreshold

/-!
# Near-cubic obligations for the actual SAT decision tables
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

variable {Ω : Type} {μ : Gauge Ω} {s : ℕ} {f : Signal Ω}

open QGCT.Quantum.Unbranched

open Filter

structure Test (L : ℕ) where
  b : ℕ
  large : 64 ≤ b
  fit : 2^b ≤ L
  dense : L ≤ 13000*2^b
  e : Domain b (2^b/b) → BitString L
  projection : Projection e
  parity : ∀ x, slice L (e x) = andreev b (2^b/b) x

lemma available (B : ℕ) : ∀ᶠ (L : ℕ) in atTop, ∃ T : Test L, B ≤ T.b := by
  filter_upwards [dense (max 64 B)] with L h
  obtain ⟨b,hb,_,hl,hu,e,hp,he⟩ := h
  have h₀ : 2^b ≤ L := (Nat.le_add_right _ _).trans hl
  exact ⟨⟨b,by omega,h₀,hu,e,hp,he⟩,show B ≤ b by omega⟩

def cubicFactor := 432 * 13000 * priceFactor

namespace Test

variable (T : Test L) {C : Circuit signature L 1}

lemma realizes (hc : ComputesSAT C) : response C T.e = andreev T.b (2^T.b/T.b) := by
  funext x
  rw [response,hc,single_apply]
  exact T.parity x

lemma large_table : 48 ≤ 2^T.b :=
  (show 48 ≤ T.b by have := T.large;omega).trans Nat.lt_two_pow_self.le

lemma budget (m : ℕ) (h : cap T.b * 2^T.b ≤ 432 * m) :
    L^3 ≤ cubicFactor * (Nat.log 2 L)^4 * m :=
  (cubic_bound T.large T.fit T.dense).trans ((Nat.mul_le_mul_left _ h).trans_eq
    (by unfold cubicFactor;ring))

theorem capped (hc : ComputesSAT C) :
    L^3 ≤ cubicFactor * (Nat.log 2 L)^4 *
      (C.size+1 + reuse C (tariff C T.e univ (cap T.b))) := by
  have h := full_charge (cap_width T.large) (cap_pos T.large) T.projection (T.realizes hc)
  have ht := Nat.mul_le_mul_left (cap T.b) T.large_table
  apply T.budget
  omega

include T in
theorem sparse (hc : ComputesSAT C) (hs : 10000000 * duplication C ≤ L) :
    L^3 ≤ cubicFactor * (Nat.log 2 L)^4 * (C.size+1) := by
  have h := fanout_charge (cap_width T.large) (cap_pos T.large) T.projection (T.realizes hc)
  have ht : 3*(216*duplication C+24) ≤ 2^T.b := by
    have hu := T.dense
    have hv := Nat.lt_two_pow_self (n:=T.b)
    have hw := T.large
    have he : 1024 ≤ 2^T.b :=
      Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 10 ≤ T.b)
    omega
  have hu := Nat.mul_le_mul_left (cap T.b) ht
  rw [Nat.mul_left_comm (cap T.b) 3] at hu
  apply T.budget
  omega

end Test

/-- This applies even with an unbounded depth of reuse, arbitrary fanout
and dead gates. The saturation level scales quadratically up to logs. -/
theorem sat_capped :
    ∀ᶠ (L : ℕ) in atTop, ∃ T : Test L,
      L^2 ≤ priceFactor * (Nat.log 2 L)^4 * cap T.b ∧
      ∀ C : Circuit signature L 1, ComputesSAT C →
        L^3 ≤ cubicFactor * (Nat.log 2 L)^4 *
          (C.size+1 + reuse C (tariff C T.e univ (cap T.b))) := by
  filter_upwards [available 64] with L h
  obtain ⟨T,_⟩ := h
  exact ⟨T,cap_bound T.large T.fit T.dense,fun _ hc => T.capped hc⟩

theorem sat_sparse :
    ∀ᶠ (L : ℕ) in atTop, ∀ C : Circuit signature L 1, ComputesSAT C →
      10000000 * duplication C ≤ L →
        L^3 ≤ cubicFactor * (Nat.log 2 L)^4 * (C.size+1) := by
  filter_upwards [available 64] with L h C hc hg
  obtain ⟨T,_⟩ := h
  exact T.sparse hc hg

end QGCT.Quantum.SatWeave
