module

public import QGCT.Quantum.SignalRatio
public import QGCT.Quantum.AssignedPacking
public import QGCT.Quantum.ForwardDensity
import Mathlib.Tactic.Linarith

/-!
# Unrestricted size bound from private or paired pivots

Discard variables with more than k direct readers, at a cost of at
most 2M/k candidates in a circuit of M gates. All remaining three-gate
certificates admit the improved packing. A forward region of asymptotic
density one half now saves one gate per six candidates.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

namespace Triples

open Backbone Components

lemma sum_readers {n : ℕ} (G : Circuit signature n 1) (H : Finset (Fin n)) :
    ∑ i ∈ H, (readers G (.input i)).card ≤ 2*G.size := by
  have hu (g : Fin G.size) (_ : g ∈ (univ : Finset _)) :
      (∑ i ∈ H, if Wire.input i ∈ args G g then 1 else 0) ≤ 2 := by
    rw [← card_filter]
    have hs : (H.filter fun i => Wire.input i ∈ args G g) ⊆ sources G (.gate g) :=
      fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    exact (card_le_card hs).trans (sources_card _ _)
  unfold readers
  simp only [card_filter]
  rw [sum_comm]
  simpa only [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,Nat.mul_comm G.size]
    using sum_le_sum hu

theorem assigned_family (hk : 1 ≤ k) (hm : 2*k+2 ≤ m) (hn : C.NoDeadGates)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    {D : Finset (Fin (m*m))} (hd : D ⊆ arcInputs m) (hr : ∀ i ∈ D, Ready C i) :
    ∃ A ⊆ arcInputs m, (∀ i ∈ A, Assignable C i) ∧ k*D.card ≤ k*A.card + 2*C.size := by
  classical
  let A := D.filter (Assignable C)
  have ha : A ⊆ D := filter_subset _ _
  have he : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    have := Nat.mul_le_mul (show 4 ≤ m by omega) (show 3 ≤ m-1 by omega)
    omega
  have hH (i) (hi : i ∈ D \ A) : k ≤ (readers C (.input i)).card := by
    obtain ⟨hD,hA⟩ := mem_sdiff.mp hi
    by_contra! hlo
    exact hA (mem_filter.mpr ⟨hD,assignable hn hc (hamiltonian_resilient hm)
      he hk (hd hD) (hr i hD) hlo.le⟩)
  have h := (sum_le_sum hH).trans (sum_readers C (D \ A))
  rw [sum_const,smul_eq_mul,Nat.mul_comm _ k] at h
  refine ⟨A,ha.trans hd,fun _ hi => (mem_filter.mp hi).2,?_⟩
  have heq := congrArg (fun x => k*x) (card_sdiff_add_card_eq_card ha)
  linarith only [h,heq]

theorem assigned_tradeoff (hk : 1 ≤ k) (hm : 14*k+24 < m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    {D : Finset (Fin (m*m))} (hd : D ⊆ arcInputs m) (hr : ∀ i ∈ D, Assignable C i) :
    ∃ s : ℕ, D.card ≤ 6*s + (6*k+9)*m ∧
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
  obtain ⟨S,hS,z,hsize,hcost⟩ := batch_assigned hc (fun i hi => hr _ (mem_filter.mp hi).1) hvar
  obtain ⟨E,hE,he⟩ := hres S hS z
  have hq := he.complexity_bound hk
  rw [← Nat.mul_assoc,show (k+1)*2 = 2*k+1+1 by omega, Nat.add_mul, Nat.one_mul] at hq
  have hrem := Nat.le_of_add_le_add_right hq
  refine ⟨S.card,by omega,?_⟩
  have hbase := forward_residual hh
  rw [← hE] at hbase
  linarith only [Nat.mul_le_mul_left (2*k+1) hbase,Nat.mul_le_mul_left (k+1) hcost,hrem]

end Triples

theorem hamiltonian_assigned_tradeoff (hk : 1 ≤ k) (hm : 14*k+24 < m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (54*k+22)*(m*m) ≤ (26*k+32)*C.size +
      (1000*k*k + 1106*k + 288)*m + (56*k+48) := by
  obtain ⟨C',hn,hsize,h,_⟩ := C.exists_noDeadGates
  have hc' : C'.Computes interpretation (single (directedHamiltonian m)) :=
    fun x => (h interpretation x).trans (hc x)
  obtain ⟨D,hd,hr,hsignal⟩ := Triples.signal_tradeoff_of_testable
    (t := 80*(2*k+1)*m) (by omega) hk
    (fun _ he => Access.matching_testable he) hn hc'
  obtain ⟨A,ha,hassign,hcount⟩ := Triples.assigned_family hk (by omega) hn hc' hd hr
  obtain ⟨s,hs,hpivot⟩ := Triples.assigned_tradeoff hk hm hc' ha hassign
  linarith only [hsignal,Nat.mul_le_mul_left (4*k) hs,Nat.mul_le_mul_left 24 hpivot,
    Nat.mul_le_mul_left 4 hcount,
    Nat.mul_le_mul_left (26*k+32) hsize,Nat.zero_le s]

theorem hamiltonian_assigned_complexity (hk : 1 ≤ k) (hm : 14*k+24 < m) :
    (54*k+22)*(m*m) ≤
      (26*k+32)*complexity interpretation (single (directedHamiltonian m)) +
      (1000*k*k + 1106*k + 288)*m + (56*k+48) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single (directedHamiltonian m))
  rw [← hs]
  exact hamiltonian_assigned_tradeoff hk hm hc

end QGCT.Quantum
