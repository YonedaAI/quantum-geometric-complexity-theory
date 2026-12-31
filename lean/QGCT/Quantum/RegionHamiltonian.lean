module

public import QGCT.Quantum.RegionSelection

/-!
# Charging conflict losses to independent exit signals

The loss of a possible second invitation is confined to vertices of
degree three. Their contribution is paid for by one-exit regions and
the higher rate of certain gates with two multiply read sources.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (mix directedHamiltonian)

namespace QGCT.Quantum

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

namespace Triples

open Backbone

open Layout ArcOrders

variable {D : Finset (Fin (m*m))}

theorem Layout.region_pack (hm : 3*k+4 < m) (hd : D ⊆ arcInputs m)
    (A : Layout C D) :
    ∃ (ρ : Orders m) (S : Finset (Fin (m*m))) (G : Finset (Fin C.size)) (z : BitString (m*m)),
      S.image (relabel ρ) ⊆ forward m k ∧
      8*D.card ≤ 36*S.card + A.crowded.card + 36*((3*k+4)*m) ∧ G.card = 3*S.card ∧
      ∀ g ∈ G, ∃ i ∈ S, Removable C i (z i) g := by
  classical
  obtain ⟨ρ,T,hT,hsize,hdis⟩ := region_selection (A := A) hd
  let U := T.filter fun i => relabel ρ i.val ∈ forward m k
  let z := fun i => if hi : i ∈ D then (A.pick ⟨i,hi⟩).bit else false
  have hd' : Set.PairwiseDisjoint (↑U) (fun i => (A.pick i).set) :=
    fun i hi j hj hne => hdis _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 hne
  refine ⟨ρ,U.image Subtype.val,U.biUnion (fun i => (A.pick i).set),z,?_,?_,?_,?_⟩
  · apply image_subset_iff.mpr
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hj).2
  · rw [card_image_of_injective _ Subtype.val_injective]
    have hx : T.card ≤ U.card + (3*k+4)*m := reserve_loss hm ρ hT
    omega
  · have he (i : ↥D) : (A.pick i).set.card = 3 := (A.pick i).triple.1
    rw [card_image_of_injective _ Subtype.val_injective,card_biUnion hd']
    simp [he,Nat.mul_comm]
  intro g hg
  obtain ⟨i,hi,hg⟩ := mem_biUnion.mp hg
  refine ⟨i.val,mem_image_of_mem _ hi,?_⟩
  simp only [z,dite_eq_left i.property]
  exact (A.pick i).triple.2 g hg

theorem Layout.packing_tradeoff (hk : 1 ≤ k) (hm : 14*k+24 < m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hd : D ⊆ arcInputs m) (A : Layout C D) :
    ∃ s : ℕ, 8*D.card ≤ 36*s + A.crowded.card + 36*((3*k+4)*m) ∧
      (2*k+1)*(m*m) + (k+2)*s ≤ (k+1)*(C.size+2) + (2*k+1)*((7*k+12)*m) := by
  have hh : 3*k+4 < m := by omega
  obtain ⟨ρ,S,G,z,hs,hsize,hG,hrem⟩ := A.region_pack hh hd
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

theorem hamiltonian_region_tradeoff (hk : 1 ≤ k) (hm : 14*k+24 < m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (21*k+8)*(m*m) ≤ (10*k+13)*C.size +
      (633*k*k + 558*k + 108)*m + (24*k+18) := by
  obtain ⟨C',hn,hsize,h,_⟩ := C.exists_noDeadGates
  have hc' : C'.Computes interpretation (single (directedHamiltonian m)) :=
    fun x => (h interpretation x).trans (hc x)
  obtain ⟨D,hd,A,hsignal⟩ := Triples.region_tradeoff
    (t := 80*(2*k+1)*m) hk (by omega)
    (fun _ he => Access.matching_testable he) hn hc'
  obtain ⟨s,hs,hpivot⟩ := A.packing_tradeoff hk hm hc' hd
  linarith only [hsignal,Nat.mul_le_mul_left k hs,
    Nat.mul_le_mul_left 36 hpivot,Nat.mul_le_mul_left (10*k+13) hsize,Nat.zero_le s]

theorem hamiltonian_region_complexity (hk : 1 ≤ k) (hm : 14*k+24 < m) :
    (21*k+8)*(m*m) ≤
      (10*k+13)*complexity interpretation (single (directedHamiltonian m)) +
      (633*k*k + 558*k + 108)*m + (24*k+18) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single (directedHamiltonian m))
  rw [← hs]
  exact hamiltonian_region_tradeoff hk hm hc

end QGCT.Quantum
