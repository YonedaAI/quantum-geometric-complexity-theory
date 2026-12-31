module

public import QGCT.Quantum.SignalRatio
public import QGCT.Quantum.ForwardDensity
import Mathlib.Tactic.Linarith

/-!
# Combining the upper triangle with simultaneous elimination

Allow arbitrary signed fixes across all forward arcs on the high
vertices. A candidate family of density d now supplies about d/10
disjoint three-gate savings per input bit.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

namespace Triples

open Backbone

theorem forward_tradeoff (hk : 1 ≤ k) (hm : 14*k+24 < m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    {D : Finset (Fin (m*m))} (hd : D ⊆ arcInputs m) (hr : ∀ i ∈ D, Ready C i) :
    ∃ s : ℕ, D.card ≤ 10*s + (6*k+9)*m ∧
      (2*k+1)*(m*m) + (k+2)*s ≤ (k+1)*(C.size+2) + (2*k+1)*((7*k+12)*m) := by
  have hh : 3*k+4 < m := by omega
  obtain ⟨ρ,hρ⟩ := forward_candidates hh hd
  let A := D.filter fun i => relabel ρ i ∈ forward m k
  have hres (S) (hS : S ⊆ A) (z) := forward_transport hh ρ
    (S := S) (image_subset_iff.mpr fun _ hi => (mem_filter.mp (hS hi)).2) z
  have hvar (S) (hS : S ⊆ A) (z : BitString (m*m)) :
      ¬Elimination.Constant (Elimination.restrict (directedHamiltonian m) S z) := by
    obtain ⟨E,hE,he⟩ := hres S hS z
    have hs : S.image (relabel ρ) ⊆ forward m k :=
      image_subset_iff.mpr fun _ hi => (mem_filter.mp (hS hi)).2
    have hlt := (card_le_card hs).trans_lt (forward_nonempty hm)
    rw [card_image_of_injective _ (relabel ρ).injective] at hlt
    exact Elimination.varies he.resilient (by omega)
  obtain ⟨S,hS,z,hsize,hcost⟩ := batch_pivots hc (fun i hi => hr _ (mem_filter.mp hi).1) hvar
  obtain ⟨E,hE,he⟩ := hres S hS z
  have hq := he.complexity_bound hk
  rw [← Nat.mul_assoc,show (k+1)*2 = 2*k+1+1 by omega, Nat.add_mul, Nat.one_mul] at hq
  have hrem := Nat.le_of_add_le_add_right hq
  refine ⟨S.card,by omega,?_⟩
  have hbase := forward_residual hh
  rw [← hE] at hbase
  linarith only [Nat.mul_le_mul_left (2*k+1) hbase,Nat.mul_le_mul_left (k+1) hcost,hrem]

end Triples

theorem hamiltonian_forward_tradeoff (hk : 1 ≤ k) (hm : 14*k+24 < m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (86*k+38)*(m*m) ≤ (42*k+40)*C.size +
      (1224*k*k + 1602*k + 480)*m + (88*k+80) := by
  obtain ⟨C',hn,hsize,h,_⟩ := C.exists_noDeadGates
  have hc' : C'.Computes interpretation (single (directedHamiltonian m)) :=
    fun x => (h interpretation x).trans (hc x)
  obtain ⟨D,hd,hr,hsignal⟩ := Triples.signal_tradeoff_of_testable
    (t := 80*(2*k+1)*m) (by omega) hk
    (fun _ he => Access.matching_testable he) hn hc'
  obtain ⟨s,hs,hpivot⟩ := Triples.forward_tradeoff hk hm hc' hd hr
  linarith only [hsignal,Nat.mul_le_mul_left (4*k) hs,Nat.mul_le_mul_left 40 hpivot,
    Nat.mul_le_mul_left (42*k+40) hsize,Nat.zero_le s]

theorem hamiltonian_forward_complexity (hk : 1 ≤ k) (hm : 14*k+24 < m) :
    (86*k+38)*(m*m) ≤
      (42*k+40)*complexity interpretation (single (directedHamiltonian m)) +
      (1224*k*k + 1602*k + 480)*m + (88*k+80) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single (directedHamiltonian m))
  rw [← hs]
  exact hamiltonian_forward_tradeoff hk hm hc

end QGCT.Quantum
