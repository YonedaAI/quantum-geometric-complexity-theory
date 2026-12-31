module

public import QGCT.Quantum.GroveMultiplicity

/-!
# Selecting a constant fraction independently of component size

Every collision involves an exterior site of at least one component.
Direct an edge from that component. Its two exterior sites each see
at most two other payments, regardless of its number of core sites.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Grove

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

open QGCT.Quantum.Tripod (inner open_layer Preset Redundant)
open QGCT.Quantum.Basin (block peaks links piece_sub connected joined
  separate unique same in_layer not_reserved Leaf Owner Core leaves owners rows
  mem_leaves mem_owners rows_core rows_direct leaves_rows)

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

/-- The two exterior sites to charge at every terminal. -/
structure Choice (A : Finset (Gain C (arcInputs m))) (k t : ℕ) where
  ends : Fin C.size → Finset (Fin C.size)
  two : ∀ y ∈ terminals A k t, (ends y).card = 2
  bonus : ∀ y ∈ terminals A k t, ∀ g ∈ ends y, Bonus A k t y g

include f in
lemma choose_ends (k t : ℕ) : Nonempty (Choice A k t) := by
  have hx (y) (hy : y ∈ terminals A k t) : ∃ G : Finset (Fin C.size),
      G.card = 2 ∧ ∀ g ∈ G, Bonus A k t y g := by
    obtain ⟨p,q,ne,ep,eq⟩ := two_bonus f hy
    refine ⟨{p,q},card_pair ne,?_⟩
    intro g hg
    rcases mem_insert.mp hg with rfl | h
    · exact ep
    exact (mem_singleton.mp h).symm ▸ eq
  choose! E ht hb using hx
  exact ⟨⟨E,ht,hb⟩⟩

namespace Choice

variable (D : Choice A k t)

def payment (y : Fin C.size) := core A k t y ∪ D.ends y

def rivals (y : Fin C.size) :=
  (D.ends y).biUnion fun g => (claims A k t g).erase y

lemma claimed (hy : y ∈ terminals A k t) (hg : g ∈ D.payment y) :
    y ∈ claims A k t g :=
  mem_filter.mpr ⟨hy,(mem_union.mp hg).imp_right (D.bonus y hy g)⟩

include f hc ht

lemma outward (hy : y ∈ terminals A k t) : (D.rivals y).card ≤ 4 := by
  have h (g) (hg : g ∈ D.ends y) : ((claims A k t g).erase y).card ≤ 2 := by
    rw [card_erase_of_mem (D.claimed hy (mem_union_right _ hg))]
    have := multiplicity f hc ht g
    omega
  exact card_biUnion_le.trans ((sum_le_sum h).trans (by simp [D.two _ hy]))

theorem select :
    ∃ S ⊆ terminals A k t, (terminals A k t).card ≤ 9*S.card ∧
      (↑S : Set (Fin C.size)).PairwiseDisjoint D.payment := by
  refine disjoint_family (d:=4) _ (fun y z => z ∈ D.rivals y) _ ?_ ?_
  · intro y hy
    refine (card_le_card ?_).trans (D.outward f hc ht hy)
    intro z e
    simp only [mem_filter] at e
    exact e.2
  intro y hy z hz ne hn
  obtain ⟨g,gy,gz⟩ := not_disjoint_iff.mp hn
  rcases mem_union.mp gy with h|h
  · rcases mem_union.mp gz with h'|h'
    · exact (ne (core_unique f hc ht hy hz (core_mem h) (core_mem h'))).elim
    exact Or.inr (mem_biUnion.mpr ⟨g,h',mem_erase.mpr ⟨ne,D.claimed hy gy⟩⟩)
  exact Or.inl (mem_biUnion.mpr ⟨g,h,mem_erase.mpr ⟨Ne.symm ne,D.claimed hz gz⟩⟩)

end Choice

end QGCT.Quantum.Grove
