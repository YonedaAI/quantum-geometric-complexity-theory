module

public import QGCT.Quantum.TripodBatch

/-!
# Charging every payable terminal to a disjoint batch

Each payment occupies at most thirteen gates and each such gate has at most two other claimants. Thus a maximal batch covers all but the terminals already meeting the first extra set, with factor twenty-seven.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}

variable (ht : 2*(k+1)^t+2 < m)

variable {S : Finset (Payment A k t)} {p₁ p₂ : Payment A k t}

open QGCT.Quantum.Localize (Assignment)

def payable (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :=
  (terminals A k t).filter fun y => ∃ p : Payment A k t, p.root = y

def claims (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (g : Fin C.size) :=
  (terminals A k t).filter fun y => Claim A k t y g

def neighbors (p : Payment A k t) :=
  insert p.root (p.gates.biUnion fun g => (claims A k t g).erase p.root)

theorem maximal (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :
    ∃ S : Finset (Payment A k t), Batch S ∧ ∀ p : Payment A k t,
      p.root ∈ terminals A k t → Disjoint p.gates (extra A) →
      ∃ q ∈ S, ¬ Disjoint p.gates q.gates := by
  let P (n : ℕ) := ∃ S : Finset (Payment A k t), Batch S ∧ S.card = n
  have h₀ : P 0 := ⟨∅,⟨by simp,by simp,by simp⟩,rfl⟩
  obtain ⟨S,D,hS⟩ := Nat.findGreatest_spec (Nat.zero_le C.size) h₀
  refine ⟨S,D,?_⟩
  intro p hp he
  by_contra! hn
  have h : p ∉ S := by
    intro h
    have : p.gates = ∅ := disjoint_self.mp (hn p h)
    have hc := p.count
    rw [this,card_empty] at hc
    omega
  have hi : Batch (insert p S) := by
    constructor
    · rw [coe_insert]
      exact Set.pairwiseDisjoint_insert.mpr ⟨D.disjoint,fun q hq _ => hn _ hq⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|e
      · exact he
      exact D.fresh _ e
    intro q hq
    rcases mem_insert.mp hq with rfl|e
    · exact hp
    exact D.active _ e
  have hb : (insert p S).card ≤ C.size := by
    have hc := hi.count
    have := card_le_univ (Batch.outputs (insert p S))
    rw [Fintype.card_fin] at this
    omega
  have := Nat.le_findGreatest hb (show P _ from ⟨_,hi,rfl⟩)
  rw [card_insert_of_notMem h] at this
  omega

include f hc ht

lemma claims_count (g : Fin C.size) : (claims A k t g).card ≤ 3 :=
  multiplicity f hc ht (filter_subset _ _) fun _ e => (mem_filter.mp e).2

lemma neighbors_count (p : Payment A k t) (hp : p.root ∈ terminals A k t) :
    (neighbors p).card ≤ 27 := by
  have hb (g) (hg : g ∈ p.gates) : ((claims A k t g).erase p.root).card ≤ 2 := by
    rw [card_erase_of_mem (show p.root ∈ claims A k t g from mem_filter.mpr ⟨hp,p.claimed g hg⟩)]
    have := claims_count f hc ht g
    omega
  have h : (p.gates.biUnion fun g => (claims A k t g).erase p.root).card ≤ 26 := by
    refine card_biUnion_le.trans ((sum_le_sum hb).trans ?_)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id]
    have := p.small
    omega
  exact (card_insert_le _ _).trans (Nat.add_le_add_right h 1)

theorem pack :
    ∃ S : Finset (Payment A k t), Batch S ∧
      (payable A k t).card ≤ 27*S.card+3*(extra A).card := by
  obtain ⟨S,D,hmax⟩ := maximal A k t
  refine ⟨S,D,?_⟩
  have hs : payable A k t ⊆ S.biUnion neighbors ∪ (extra A).biUnion (claims A k t) := by
    intro y hy
    obtain ⟨ey,p,rfl⟩ := mem_filter.mp hy
    by_cases h : Disjoint p.gates (extra A)
    · obtain ⟨q,hq,e⟩ := hmax p ey h
      obtain ⟨g,eg,eh⟩ := not_disjoint_iff.mp e
      refine mem_union_left _ (mem_biUnion.mpr ⟨q,hq,mem_insert.mpr ?_⟩)
      by_cases he : p.root = q.root
      · exact Or.inl he
      exact Or.inr (mem_biUnion.mpr ⟨g,eh,mem_erase.mpr
        ⟨he,mem_filter.mpr ⟨ey,p.claimed g eg⟩⟩⟩)
    obtain ⟨g,eg,eh⟩ := not_disjoint_iff.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨g,eh,mem_filter.mpr ⟨ey,p.claimed g eg⟩⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine card_biUnion_le.trans ((sum_le_sum fun p hp =>
      neighbors_count f hc ht p (D.active p hp)).trans_eq ?_)
    simp [mul_comm]
  exact card_biUnion_le.trans ((sum_le_sum fun g _ =>
    claims_count f hc ht g).trans_eq (by simp [mul_comm]))

end QGCT.Quantum.Tripod
