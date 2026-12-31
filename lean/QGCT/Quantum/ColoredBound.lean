module

public import QGCT.Quantum.ColoredPacking
public import QGCT.Quantum.AssignedBound

/-!
# Circuit size from order-dependent three-color selections

After discarding inputs with more than k readers, choose compatible
triples and a vertex order together. The gate savings survive arbitrary
fanout, and the residual function admits the same zero restrictions
used for the uncolored selection.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (mix directedHamiltonian)

namespace QGCT.Quantum

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

namespace Triples

open Backbone

theorem colored_tradeoff (hk : 1 ≤ k) (hm : 14*k+24 < m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    {D : Finset (Fin (m*m))} (hd : D ⊆ arcInputs m) (hr : ∀ i ∈ D, Assignable C i) :
    ∃ s : ℕ, 7*D.card ≤ 36*s + 36*((3*k+4)*m) ∧
      (2*k+1)*(m*m) + (k+2)*s ≤ (k+1)*(C.size+2) + (2*k+1)*((7*k+12)*m) := by
  have hh : 3*k+4 < m := by omega
  obtain ⟨ρ,S,G,z,hs,hsize,hG,hrem⟩ := Layout.colored_pack hh hd hr
  obtain ⟨E,hE,he⟩ := forward_transport hh ρ hs z
  have hv : ¬Elimination.Constant (Elimination.restrict (directedHamiltonian m) S z) := by
    have hlt := (card_le_card hs).trans_lt (forward_nonempty hm)
    rw [card_image_of_injective _ (relabel ρ).injective] at hlt
    exact Elimination.varies he.resilient (by omega)
  have ha : Elimination.Restriction (mix S z) := by
    intro i
    by_cases hi : i ∈ S
    · exact Or.inl ⟨z i,fun x => by simp [mix,hi]⟩
    · exact Or.inr (fun x => by simp [mix,hi])
  have hcost : complexity interpretation
      (single (Elimination.restrict (directedHamiltonian m) S z)) + 3 * S.card ≤ C.size := by
    rw [← hG]
    apply Elimination.complexity_restriction_le ha hc hv
    intro g hg
    obtain ⟨i,hi,hr'⟩ := hrem g hg
    exact hr'.2 _ (fun x => by simp [mix,hi])
  have hq := he.complexity_bound hk
  rw [← Nat.mul_assoc,show (k+1)*2 = 2*k+1+1 by omega, Nat.add_mul, Nat.one_mul] at hq
  have hres := Nat.le_of_add_le_add_right hq
  refine ⟨S.card,hsize,?_⟩
  have hbase := forward_residual hh
  rw [← hE] at hbase
  linarith only [Nat.mul_le_mul_left (2*k+1) hbase,Nat.mul_le_mul_left (k+1) hcost,hres]

end Triples

theorem hamiltonian_colored_tradeoff (hk : 1 ≤ k) (hm : 14*k+24 < m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (330*k+130)*(m*m) ≤ (158*k+200)*C.size +
      (6928*k*k + 7322*k + 1728)*m + (344*k+288) := by
  obtain ⟨C',hn,hsize,h,_⟩ := C.exists_noDeadGates
  have hc' : C'.Computes interpretation (single (directedHamiltonian m)) :=
    fun x => (h interpretation x).trans (hc x)
  obtain ⟨D,hd,hr,hsignal⟩ := Triples.signal_tradeoff_of_testable
    (t := 80*(2*k+1)*m) (by omega) hk
    (fun _ he => Access.matching_testable he) hn hc'
  obtain ⟨A,ha,hassign,hcount⟩ := Triples.assigned_family hk (by omega) hn hc' hd hr
  obtain ⟨s,hs,hpivot⟩ := Triples.colored_tradeoff hk hm hc' ha hassign
  linarith only [Nat.mul_le_mul_left 7 hsignal,Nat.mul_le_mul_left (4*k) hs,
    Nat.mul_le_mul_left 144 hpivot,Nat.mul_le_mul_left 28 hcount,
    Nat.mul_le_mul_left (158*k+200) hsize,Nat.zero_le s]

theorem hamiltonian_colored_complexity (hk : 1 ≤ k) (hm : 14*k+24 < m) :
    (330*k+130)*(m*m) ≤
      (158*k+200)*complexity interpretation (single (directedHamiltonian m)) +
      (6928*k*k + 7322*k + 1728)*m + (344*k+288) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single (directedHamiltonian m))
  rw [← hs]
  exact hamiltonian_colored_tradeoff hk hm hc

end QGCT.Quantum
