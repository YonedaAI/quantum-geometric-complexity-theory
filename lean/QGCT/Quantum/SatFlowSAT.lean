module

public import QGCT.Quantum.SatFlowPadding

/-!
# Gate-sharing and information lower bounds at every large SAT length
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

def ComputesSAT (C : Circuit signature L 1) :=
  C.Computes interpretation (single (Prefix.sat.language.slice L))

lemma ComputesSAT.response_eq (hc : ComputesSAT C)
    (he : ∀ u, Prefix.sat.language.slice L (e u) = parity n u) :
    response C e = parity n := by
  funext u
  rw [response,hc,single_apply,he]

/-- A single projection at each sufficiently large length works for all
circuits, regardless of size, reuse, depth, or presence of dead gates. -/
theorem sat_entropy (hl : 6740 ≤ L) :
    ∃ n, L ≤ 13000*n ∧ ∃ e : BitString n → BitString L, Projection e ∧
      ∀ C : Circuit signature L 1, ComputesSAT C →
        (L:ℝ)^2 ≤ 13000^2 * (reads C e * entropy (record C e (roots C))) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection hl
  refine ⟨n,hn,e,hp,?_⟩
  intro C hc
  have hs : (L:ℝ) ≤ 13000*n := by exact_mod_cast hn
  refine (pow_le_pow_left₀ (by positivity) hs 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (parity_info hp (hc.response_eq he)) (by positivity)

/-- Squared length is bounded by the product of two genuine counts in
the shared Boolean DAG. No semantic certificate hypothesis is needed. -/
theorem sat_shared (hl : 6740 ≤ L) (hc : ComputesSAT C) :
    L^2 + 13000^2*(2*(shared C).card)*((shared C).card+1) ≤
      13000^2*(2*C.size+1)*((shared C).card+1) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection hl
  have hi := parity_reuse hp (hc.response_eq he)
  have ht := shared_reads C e
  have hu := Nat.pow_le_pow_left hn 2
  rw [mul_pow] at hu
  calc
    _ ≤ 13000^2 * (reads C e * ((shared C).card+1)) + _ :=
      Nat.add_le_add_right (hu.trans (Nat.mul_le_mul_left _ hi)) _
    _ = 13000^2 * (reads C e + 2*(shared C).card)*((shared C).card+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)

theorem sat_live (hl : 6740 ≤ L) (hc : ComputesSAT C) (ha : C.NoDeadGates) :
    L^2 + 13000^2*(shared C).card*((shared C).card+1) ≤
      13000^2*(C.size+1)*((shared C).card+1) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection hl
  have hi := Nat.mul_le_mul_left (13000^2) (parity_live hp (hc.response_eq he) ha)
  have hu := Nat.pow_le_pow_left hn 2
  rw [mul_pow] at hu
  rw [Nat.mul_add] at hi
  nlinarith only [hu,hi]

theorem sat_formula (hl : 6740 ≤ L) (hc : ComputesSAT C) (ha : C.NoDeadGates)
    (hs : ∀ g : Fin C.size, uses C (.gate g) ≤ 1) :
    L^2 ≤ 13000^2*(C.size+1) := by
  have hu : shared C = ∅ :=
    eq_empty_of_forall_notMem fun g hg => by have := (mem_shared _).mp hg;have := hs g;omega
  simpa [hu] using sat_live hl hc ha

/-- Every linear-size family needs linear joint entropy on the actual
shared signal transcript at every sufficiently large length. -/
theorem sat_linear_entropy (hl : 6740 ≤ L) (a : ℕ) :
    ∃ n, L ≤ 13000*n ∧ ∃ e : BitString n → BitString L, Projection e ∧
      ∀ C : Circuit signature L 1, ComputesSAT C → C.size ≤ a*L →
        (L:ℝ) ≤ 13000^2 * (2*a+1) * entropy (record C e (roots C)) := by
  obtain ⟨n,hn,e,hp,h⟩ := sat_entropy hl
  refine ⟨n,hn,e,hp,?_⟩
  intro C hc hs
  have hu : reads C e ≤ (2*a+1)*L := by
    have := reads_bound C e
    rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
    omega
  have ht : (reads C e:ℝ) ≤ (2*a+1)*L := by exact_mod_cast hu
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < L by exact_mod_cast (show 0 < L by omega))
  rw [← sq]
  refine (h C hc).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht (entropy_nonneg _)) (by positivity)).trans_eq (by ring)

end QGCT.Quantum.SatFlow
