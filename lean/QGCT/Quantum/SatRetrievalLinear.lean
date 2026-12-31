module

public import QGCT.Quantum.SatRetrievalTradeoff

/-!
# A linear number of independently assignable reused gate values
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatRetrieval

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type} {ρ : BitString n → K}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

variable {γ a : ℕ}

lemma threshold_bounds (hk : 0 < k) (hg : 2*C.size+1 ≤ γ*k) (hq : γ^2 ≤ 2^q)
    (hb : γ*(b+3) ≤ k) :
    2*(shared C).card ≤ (k/γ+1)*2^q ∧
    reads C e * (2*(k/γ+1)+b+1) < (2*k)^2 ∧ k < γ*(k/γ+1) := by
  have hγ : 0 < γ := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hg;omega)
  have ht : k < γ*(k/γ+1) := Nat.lt_mul_div_succ _ hγ
  refine ⟨?_,?_,ht⟩
  · have hs : (shared C).card ≤ C.size := by simpa using card_le_univ (shared C)
    calc
      _ ≤ γ*k := by omega
      _ ≤ γ*(γ*(k/γ+1)) := Nat.mul_le_mul_left _ ht.le
      _ = (k/γ+1)*γ^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hq
  have hr := (reads_bound C e).trans hg
  have hv : γ*(2*(k/γ+1)+b+1) ≤ 3*k := by
    nlinarith only [hb,Nat.div_mul_le_self k γ]
  calc
    _ ≤ γ*k*(2*(k/γ+1)+b+1) := Nat.mul_le_mul_right _ hr
    _ = k*(γ*(2*(k/γ+1)+b+1)) := by ring
    _ ≤ k*(3*k) := Nat.mul_le_mul_left _ hv
    _ < _ := by nlinarith only [Nat.mul_pos hk hk]

/-- A single set of actual reused gates realizes every binary pattern
while the public observation and arbitrary supplementary data stay fixed.
The logarithmic parameter depends on the linear size coefficient. -/
theorem linear (π : Layout n k r) (hk : 0 < k) (hp : Projection e)
    (hc : response C e = parity n) (hg : 2*C.size+1 ≤ γ*k) (hq : γ^2 ≤ 2^q)
    (hs : Budget (π.view false) σ b) (hb : γ*(b+3) ≤ k) :
    ∃ D : Free C e (π.view false) σ, k < γ*q*D.size := by
  obtain ⟨hm,hr,ht⟩ := threshold_bounds (e:=e) hk hg hq hb
  obtain ⟨D,hD⟩ := extract hs (narrow_shared hm) (high_entropy π hp hc hr)
  exact ⟨D,by rw [Nat.mul_assoc];exact ht.trans_le (Nat.mul_le_mul_left _ hD.le)⟩


end QGCT.Quantum.SatRetrieval
