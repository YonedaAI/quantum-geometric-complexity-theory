module

public import QGCT.Quantum.SharedBound
public import QGCT.Quantum.SignalTradeoff
public import QGCT.Quantum.PivotPacking
public import QGCT.Quantum.ArcDensity
public import QGCT.Quantum.MatchingTest
import Mathlib.Tactic.Linarith

/-!
# Joint signal and simultaneous elimination bound

On arbitrary shared circuits, early signals and raw readers pay for
the variables without oriented triples. A relabeling places many of
the remaining variables inside a rectangle, where earliest-pivot
packing can exploit their simultaneous savings. Matching queries
make all losses explicit and polynomial in the test size.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

namespace Triples

open Backbone

theorem pivot_tradeoff (hk : 1 ≤ k) (hm : 60*k+50 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    {D : Finset (Fin (m*m))} (hd : D ⊆ arcInputs m) (hr : ∀ i ∈ D, Ready C i) :
    ∃ s : ℕ, D.card ≤ 20*s + (12*k+9)*m ∧
      (2*k+1)*(m*m) + (k+2)*s ≤ (k+1)*(C.size+2) + (2*k+1)*((14*k+12)*m) := by
  obtain ⟨ρ,hρ⟩ := sharp_candidates hm hd
  let A := D.filter fun i => relabel ρ i ∈ rectangle m k
  have hs {S : Finset (Fin (m*m))} (hS : S ⊆ A) : S.image (relabel ρ) ⊆ rectangle m k :=
    image_subset_iff.mpr fun _ hi => (mem_filter.mp (hS hi)).2
  have hvar (S : Finset (Fin (m*m))) (hS : S ⊆ A) (z : BitString (m*m)) :
      ¬Elimination.Constant (Elimination.restrict (directedHamiltonian m) S z) := by
    obtain ⟨E,hE,he⟩ := relabeled_resilience hm ρ (hs hS) z
    have hlt := (card_le_card (hs hS)).trans_lt (residual_nonempty hm)
    rw [card_image_of_injective _ (relabel ρ).injective] at hlt
    exact Elimination.varies he.resilient (by omega)
  obtain ⟨S,hS,z,hsize,hcost⟩ := batch_pivots hc (fun i hi => hr _ (mem_filter.mp hi).1) hvar
  obtain ⟨E,hE,he⟩ := relabeled_resilience hm ρ (hs hS) z
  have hq := he.complexity_bound hk
  have hrem : (2*k+1)*E.card ≤ (k+1)*
      (complexity interpretation (single (Elimination.restrict (directedHamiltonian m) S z))+2) := by
    rw [← Nat.mul_assoc,show (k+1)*2 = 2*k+1+1 by omega, Nat.add_mul, Nat.one_mul] at hq
    exact Nat.le_of_add_le_add_right hq
  refine ⟨S.card,?_,?_⟩
  · omega
  have hbase := residual_size hm
  rw [← hE] at hbase
  have hg := Nat.mul_le_mul_left (2*k+1) hbase
  have hsav := Nat.mul_le_mul_left (k+1) hcost
  linarith only [hg,hsav,hrem]

end Triples

/-- A finite inequality for every shared De Morgan DAG computing the
directed Hamiltonian predicate on its original matrix inputs. -/
theorem hamiltonian_signal_tradeoff (hk : 1 ≤ k) (hm : 60*k+50 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (166*k+78)*(m*m) ≤ (82*k+80)*C.size +
      (2928*k*k + 3402*k + 960)*m + (168*k+160) := by
  obtain ⟨C',hn,hsize,h,_⟩ := C.exists_noDeadGates
  have hc' : C'.Computes interpretation (single (directedHamiltonian m)) :=
    fun x => (h interpretation x).trans (hc x)
  obtain ⟨D,hd,hr,hsignal⟩ := Triples.signal_tradeoff_of_testable
    (t := 80*(2*k+1)*m) (by omega) hk
    (fun _ he => Access.matching_testable he) hn hc'
  obtain ⟨s,hs,hpivot⟩ := Triples.pivot_tradeoff hk hm hc' hd hr
  have h₁ := Nat.mul_le_mul_left (4*k) hs
  have h₂ := Nat.mul_le_mul_left 80 hpivot
  have h₃ := Nat.mul_le_mul_left (82*k+80) hsize
  linarith only [hsignal,h₁,h₂,h₃,Nat.zero_le s]

theorem hamiltonian_signal_complexity (hk : 1 ≤ k) (hm : 60*k+50 ≤ m) :
    (166*k+78)*(m*m) ≤
      (82*k+80)*complexity interpretation (single (directedHamiltonian m)) +
      (2928*k*k + 3402*k + 960)*m + (168*k+160) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single (directedHamiltonian m))
  rw [← hs]
  exact hamiltonian_signal_tradeoff hk hm hc

end QGCT.Quantum
