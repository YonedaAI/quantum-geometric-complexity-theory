module

public import QGCT.Quantum.SatMomentTower

/-!
# Sharp shared-wire cost comparisons on a fixed SAT parity promise
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatMoment

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched SatBlock SatConditional
open scoped Classical BigOperators

variable {n L b c d g h i j k l m p q r s t u w z D H M N R : ℕ}
    {e : BitString n → BitString L} {a : Fin n → Fin L}
    {C : Circuit signature L 1} {P : Finset (Pins C)} {η : ℕ → ℕ}

variable {F : ℕ → Circuit signature L 1}

/-- No gate budget is assumed. Staying within a constant factor of
the prescribed rivals at these scales forces quadratic size for
bounded deletions. The response may have any drift at least n. -/
theorem quadratic (hp : Projection e) (hg : (n:ℝ) ≤ drift (response C e))
    (hf : Benchmarks e 1 F) (h : Passes C e F D R) :
    n^2 ≤ (D+1)*(2*C.size+n)*(64 + (factor*R)^6) := by
  have hv : n ≤ (D+1)*(2*C.size+n) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have ht : 64 * ((D+1)*(2*C.size+n)) ≤ (D+1)*(2*C.size+n)*(64 + (factor*R)^6) :=
    by rw [mul_comm 64];exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  by_cases hn : 64 ≤ n
  · obtain ⟨P,hP,hh⟩ := h.tests hf
    obtain ⟨a,ha⟩ := SatReuse.selectors
      (g:=fun x => (F 0).program.trace interpretation x ((F 0).outputs 0)) hp
      (fun x => congrFun (hf 0).1.1 x)
    have hm := Nat.mul_le_mul_right (2*C.size+n) (Nat.add_le_add_right hP 1)
    by_cases he : 2*((P.card+1)*(2*C.size+n)) ≤ n^2
    · obtain ⟨i,hi,hx⟩ := sixth_power hn hp hg he
      have hs := hh.sixth ha (by decide) (by omega) i hi
      rw [one_pow,one_mul] at hs
      have hu := hx.trans (Nat.mul_le_mul (Nat.mul_le_mul_left (128^7) hm) hs)
      have h₀ : 0 < n := by omega
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < n^6*(64^i)^2)
      unfold factor
      linarith only [hu,Nat.zero_le (n^6*(64^i)^2*((D+1)*(2*C.size+n))),
        Nat.zero_le (n^6*(64^i)^2*((D+1)*(2*C.size+n))*R^6)]
    omega
  refine le_trans ?_ ht
  rw [sq]
  exact Nat.mul_le_mul (by omega) hv


/-- The lower comparison uses a finite list of predetermined
rivals. For the upper comparison one incumbent and one deletion
set handle every threshold and every rival under its size ceiling. -/
def Minimax (e : BitString n → BitString L) (r s D : ℕ)
    (F : ℕ → Circuit signature L 1) :=
  (∀ (C : Circuit signature L 1) (R : ℕ),
    Within C e r → Passes C e F D R → scale n r s D (factor*R)) ∧
  (∀ R : ℕ, scale n r s D R →
    ∃ (C : Circuit signature L 1) (P : Finset (Pins C)),
      P.card ≤ D ∧ Within C e r ∧ Competes C e s P (factor*R))

def RootBounds (e : BitString n → BitString L) (r D : ℕ) :=
  (∀ (C : Circuit signature L 1) (P : Finset (Pins C)),
    P.card ≤ D → Within C e r → span n r D * n ≤ 53*SatMoment.roots C e P) ∧
  ∃ (C : Circuit signature L 1) (P : Finset (Pins C)),
    P.card ≤ D ∧ Within C e r ∧ SatMoment.roots C e P ≤ 102*span n r D*n

theorem minimax (hp : Projection e) (ha : ∀ x, e x ∘ a = x)
    (hf : Benchmarks e s F) (hr : 0 < r) (hs : 0 < s) (hns : 196*s ≤ n)
    (hn : 196*r*(D+1) ≤ n) :
    Minimax e r s D F :=
  ⟨fun _ _ hc h => necessary hp hc hf h hr hs (by omega) hn,
    fun _ hR => sufficient hp ha hr hs hns hn hR⟩

theorem root_bounds (hp : Projection e) (ha : ∀ x, e x ∘ a = x)
    (hr : 0 < r) (hn : 196*r*(D+1) ≤ n) :
    RootBounds e r D :=
  ⟨fun _ _ hD hc => root_lower hp hc hr hD hn,root_upper ha hr hn⟩

/-- One raw SAT projection works for all the rates and all deletion
budgets. The upper witnesses and the rivals agree with SAT on this
projection alone. An everywhere-correct circuit is automatically an
eligible incumbent on the projection when its size fits the budget. -/
theorem sat_moments (hl : 6740 ≤ L) :
    ∃ (n : ℕ) (e : BitString n → BitString L),
      L ≤ 13000*n ∧ Projection e ∧ (∀ x, Table L (e x) = parity n x) ∧
      (∀ r D, 0 < r → 196*r*(D+1) ≤ n → RootBounds e r D) ∧
      (∀ s, 0 < s → 196*s ≤ n →
        ∃ F, Benchmarks e s F ∧ ∀ r D, 0 < r → 196*r*(D+1) ≤ n → Minimax e r s D F) ∧
      ∃ F, Benchmarks e 1 F ∧
        ∀ (C : Circuit signature L 1), ComputesSAT C → ∀ D R, Passes C e F D R →
          n^2 ≤ (D+1)*(2*C.size+n)*(64 + (factor*R)^6) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection hl
  obtain ⟨a,ha⟩ := SatReuse.selectors hp he
  refine ⟨n,e,hn,hp,he,fun _ _ hr h => root_bounds hp ha hr h,?_,?_⟩
  · intro s hs hns
    obtain ⟨F,hF⟩ := benchmarks ha hs (by omega)
    exact ⟨F,hF,fun _ _ hr h => minimax hp ha hF hr hs hns h⟩
  obtain ⟨F,hF⟩ := benchmarks ha (by decide : 0 < 1) (by omega)
  refine ⟨F,hF,?_⟩
  intro C hC D R h
  have hd : (n:ℝ) ≤ drift (response C e) := by
    rw [hC.response_eq he]
    exact parity_sensitivity _
  exact quadratic hp hd hF h


end QGCT.Quantum.SatMoment
