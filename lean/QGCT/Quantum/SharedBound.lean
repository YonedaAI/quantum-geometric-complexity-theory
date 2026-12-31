module

public import QGCT.Quantum.TriplePacking
public import QGCT.Quantum.ArcSymmetry
public import QGCT.Quantum.HamiltonianDAG
import Mathlib.Tactic.Linarith

/-!
# Combining arguments for all shared De Morgan circuits

Separate the nondiagonal variables into those with removable triples
and those that start two-gate chains. The latter are constrained by
the three-row test. From the former, place a fifth in a rectangle and
pack disjoint triples for at least a twelfth of those. The sparse
backbone supports the residual circuit even after simultaneous fixes.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

namespace Triples

open Backbone

lemma chain_tradeoff (hm : 48 ≤ m) (hn : C.NoDeadGates)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    ∃ D ⊆ arcInputs m, (∀ i ∈ D, Rich C i) ∧
      70 * (m*m) ≤ 32 * C.size + 70 * D.card + 1510 * m + 96 := by
  classical
  let D := (arcInputs m).filter (Rich C)
  let E := arcInputs m \ D
  have hd : D ⊆ arcInputs m := filter_subset _ _
  have he : E ⊆ arcInputs m := sdiff_subset
  have hsum : E.card + D.card = m * (m-1) := by
    rw [← card_arcInputs]; exact card_sdiff_add_card_eq_card hd
  have hprod : m * (m-1) + m = m*m := by
    rw [← Nat.mul_one m, Nat.mul_one, ← show m*(m-1+1) = m*m by rw [Nat.sub_add_cancel (by omega)],
      Nat.mul_add, Nat.mul_one]
  refine ⟨D,hd,fun i hi => (mem_filter.mp hi).2,?_⟩
  by_cases hs : 1 < E.card
  swap
  · omega
  have h₁ : Resilient (directedHamiltonian m) E 1 :=
    fun i hi => hamiltonian_resilient (by omega) i (he hi)
  have h₂ := Switch.hamiltonian_testable (k := 7) hm he
  have hs' : ∀ i ∈ E, ¬Rich C i :=
    fun i hi h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨he hi,h⟩)
  obtain ⟨R⟩ := chains hn hc h₁ hs hs'
  have h := Components.Chains.size_bound hn hc h₁ h₂ hs R
  omega

lemma residual_size (hm : 60*k+50 ≤ m) :
    m*m ≤ (freeArcs m (2*k)).card + (14*k+12)*m := by
  have hg := product_gap m (3*(2*k)+4) (4*(2*k)+8)
  rw [show 3*(2*k)+4 + (4*(2*k)+8) = 14*k+12 by omega] at hg
  exact hg.trans (Nat.add_le_add_right (card_free (by omega)) _)

lemma residual_nonempty (hm : 60*k+50 ≤ m) :
    (rectangle m k).card < (freeArcs m (2*k)).card := by
  have h := residual_size hm
  have h₁ := (card_rectangle hm).2
  have h₂ := Nat.mul_lt_mul_of_pos_right
    (show m/2 + (14*k+12) < m by omega) (show 0 < m by omega)
  rw [Nat.add_mul] at h₂
  omega

theorem triple_tradeoff (hk : 1 ≤ k) (hm : 60*k+50 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    {D : Finset (Fin (m*m))} (hd : D ⊆ arcInputs m) (hr : ∀ i ∈ D, Rich C i) :
    ∃ s : ℕ, D.card ≤ 60*s ∧
      (2*k+1)*(m*m) + (k+2)*s ≤ (k+1)*(C.size+2) + (2*k+1)*((14*k+12)*m) := by
  obtain ⟨ρ,hρ⟩ := many_candidates hm hd
  let A := D.filter fun i => relabel ρ i ∈ rectangle m k
  have hs {S : Finset (Fin (m*m))} (hS : S ⊆ A) : S.image (relabel ρ) ⊆ rectangle m k :=
    image_subset_iff.mpr fun _ hi => (mem_filter.mp (hS hi)).2
  have hvar (S : Finset (Fin (m*m))) (hS : S ⊆ A) (z : BitString (m*m)) :
      ¬Elimination.Constant (Elimination.restrict (directedHamiltonian m) S z) := by
    obtain ⟨E,hE,he⟩ := relabeled_resilience hm ρ (hs hS) z
    have hlt := (card_le_card (hs hS)).trans_lt (residual_nonempty hm)
    rw [card_image_of_injective _ (relabel ρ).injective] at hlt
    exact Elimination.varies he.resilient (by omega)
  obtain ⟨S,hS,z,hsize,hcost⟩ := batch hc (fun i hi => hr _ (mem_filter.mp hi).1) hvar
  obtain ⟨E,hE,he⟩ := relabeled_resilience hm ρ (hs hS) z
  have hq := he.complexity_bound hk
  have hrem : (2*k+1)*E.card ≤ (k+1)*
      (complexity interpretation (single (Elimination.restrict (directedHamiltonian m) S z))+2) := by
    rw [← Nat.mul_assoc,show (k+1)*2 = 2*k+1+1 by omega, Nat.add_mul, Nat.one_mul] at hq
    exact Nat.le_of_add_le_add_right hq
  refine ⟨S.card, hρ.trans ((Nat.mul_le_mul_left 5 hsize).trans_eq (by ring)), ?_⟩
  have hbase := residual_size hm
  rw [← hE] at hbase
  have hg := Nat.mul_le_mul_left (2*k+1) hbase
  have hsav := Nat.mul_le_mul_left (k+1) hcost
  linarith only [hg,hsav,hrem]

end Triples

/-- A parameterized finite bound. Dividing by m² and taking successively
large m and k gives the leading coefficient 8470 / 4232. -/
theorem hamiltonian_shared_tradeoff (hk : 1 ≤ k) (hm : 60*k+50 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (8470*k+4340)*(m*m) ≤ (4232*k+4264)*C.size +
      (4200*(2*k+1)*(14*k+12) + 1510*(k+2))*m + (8400*(k+1) + 96*(k+2)) := by
  obtain ⟨C',hn,hsize,h,_⟩ := C.exists_noDeadGates
  have hc' : C'.Computes interpretation (single (directedHamiltonian m)) :=
    fun x => (h interpretation x).trans (hc x)
  obtain ⟨D,hd,hr,hchain⟩ := Triples.chain_tradeoff (by omega) hn hc'
  obtain ⟨s,hs,htr⟩ := Triples.triple_tradeoff hk hm hc' hd hr
  have h₁ := Nat.mul_le_mul_left (k+2) hchain
  have h₂ := Nat.mul_le_mul_left (70*(k+2)) hs
  have h₃ := Nat.mul_le_mul_left 4200 htr
  have h₄ := Nat.mul_le_mul_left (4232*k+4264) hsize
  linarith only [h₁,h₂,h₃,h₄]

end QGCT.Quantum
