module

public import QGCT.Quantum.SatFlowSymmetry

/-!
# Near-quadratic SAT bounds with limited order-sensitive reuse
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

variable {R P : Finset (Pins C)} {v w : Pins C}

variable {d : BitString (Span b) → BitString L} {f : Dictionary b}
    {u v' : BitString (Count b)}

lemma column_capacity (hb : 0 < b) (hp : Projection d) (hs : Specializes b d)
    (hc : ComputesSAT C)
    (h : ∀ j : Fin b, ∃ x, localEntropy C (bind d (parity b)) (column j) x ≤ k) :
    b*(Rows b)^2 ≤ 4*(2*C.size+1)*k := by
  obtain ⟨j,hj⟩ := column_lower hb hp hs hc
  obtain ⟨x,hx⟩ := h j
  exact_mod_cast (hj x).trans (mul_le_mul_of_nonneg_left hx (by positivity))

/-- At most 2^k different shared records per row orbit on the parity
dictionary force a near-quadratic circuit. Only the two central layers
of each homogeneous column restriction are needed in the proof. -/
theorem permutation_bound (hb : 0 < b) (hp : Projection d) (hs : Specializes b d)
    (hc : ComputesSAT C) (h : ∀ z,
      ((block inventory z).image (sharedRecord C d (parity b))).card ≤ 2^k) :
    b*(Rows b)^2 ≤ 4*(2*C.size+1)*(k+1) :=
  column_capacity hb hp hs hc fun j => ⟨_,strip_bound j h⟩

theorem permutation_gates (hb : 0 < b) (hp : Projection d) (hs : Specializes b d)
    (hc : ComputesSAT C) (h : ∀ z, (variations C d (parity b) z).card ≤ k) :
    b*(Rows b)^2 ≤ 4*(2*C.size+1)*(k+1) :=
  permutation_bound hb hp hs hc fun z => (records_in_orbit C d (parity b) z).trans
    (Nat.pow_le_pow_right (by decide) (h z))

lemma logarithmic (hb : 0 < b) (hl : 3000*Count b+740 ≤ L) (hu : L ≤ 13000*Count b)
    (h : b * (Rows b)^2 ≤ m) : L^2 ≤ 13000^2 * Nat.log 2 L * m := by
  have hw : b ≤ Nat.log 2 L := by
    apply Nat.le_log_of_pow_le (by decide)
    have he : Rows b ≤ Count b := Nat.le_mul_of_pos_right _ hb
    unfold Rows at he
    omega
  calc
    _ ≤ (13000*Count b)^2 := Nat.pow_le_pow_left hu _
    _ = 13000^2 * b * (b * (Rows b)^2) := by unfold Count;ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hw) h

/-- This uses one projection at each length, fixed before the circuit
and the compression budget. It allows a different background in each
column, chosen after seeing the entire circuit. -/
theorem sat_columns (hl : 6740 ≤ L) :
    ∃ b, 0 < b ∧ L ≤ 13000*Count b ∧
    ∃ d : BitString (Span b) → BitString L, Projection d ∧ Specializes b d ∧
      ∀ C : Circuit signature L 1, ComputesSAT C → ∀ k : ℕ,
        (∀ j : Fin b, ∃ x, localEntropy C (bind d (parity b)) (column j) x ≤ k) →
          L^2 ≤ 13000^2 * Nat.log 2 L * (4*(2*C.size+1)*k) := by
  obtain ⟨b,hb,h₀,h₁⟩ := scale hl
  obtain ⟨d,hp,hs⟩ := common_projection hb h₀
  exact ⟨b,hb,h₁,d,hp,hs,fun _ hc _ h =>
    logarithmic hb h₀ h₁ (column_capacity hb hp hs hc h)⟩

theorem sat_permutation (hl : 6740 ≤ L) :
    ∃ b, 0 < b ∧ L ≤ 13000*Count b ∧
    ∃ d : BitString (Span b) → BitString L, Projection d ∧ Specializes b d ∧
      ∀ C : Circuit signature L 1, ComputesSAT C → ∀ k : ℕ,
        (∀ z, ((block inventory z).image (sharedRecord C d (parity b))).card ≤ 2^k) →
          L^2 ≤ 13000^2 * Nat.log 2 L * (4*(2*C.size+1)*(k+1)) := by
  obtain ⟨b,hb,h₀,h₁⟩ := scale hl
  obtain ⟨d,hp,hs⟩ := common_projection hb h₀
  exact ⟨b,hb,h₁,d,hp,hs,fun _ hc _ h =>
    logarithmic hb h₀ h₁ (permutation_bound hb hp hs hc h)⟩

end QGCT.Quantum.SatFlow
