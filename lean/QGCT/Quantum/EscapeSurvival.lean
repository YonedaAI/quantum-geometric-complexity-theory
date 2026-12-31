module

public import QGCT.Quantum.EscapeRegion

/-!
# Every selected label has a reader leading beyond the enclosed gates

If both immediate successors were enclosed, follow them to the controlled exits. The original projection theorem would require more distinct controls than the two bounded regions can contain.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)


def outer (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :=
  available A \ layer A k t

theorem two_survive (f : Rigid A) (ag : Arm A i g) (ar : Arm A i r)
    (dg : g ∈ reserved A) (dr : r ∈ reserved A) (ne : g ≠ r)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hm : 2*(k+1)^t+2 < m) :
    ∃ d, Reads C i d ∧ ∃ h ∈ outer A k t, Feeds C d h := by
  have eg := ag.reads
  have er := ar.reads
  obtain ⟨u,hu,eu⟩ := Pivotal.use_available f g dg
  obtain ⟨v,hv,ev⟩ := Pivotal.use_available f r dr
  by_cases ku : u ∈ layer A k t
  swap
  · exact ⟨g,eg,u,mem_sdiff.mpr ⟨hu,ku⟩,eu⟩
  by_cases kv : v ∈ layer A k t
  swap
  · exact ⟨r,er,v,mem_sdiff.mpr ⟨hv,kv⟩,ev⟩
  obtain ⟨U,htu,hU,cU⟩ := envelope (mem_union_right _ ku)
  obtain ⟨V,htv,hV,cV⟩ := envelope (mem_union_right _ kv)
  let Q := U ∪ V
  let P := insert g (insert r (Q \ reserved A))
  have hQ : Enclosed A Q := by
    intro a ha hn
    rcases mem_union.mp ha with he|he
    · obtain ⟨b,o,s⟩ := hU a he hn
      exact ⟨b,o,s.trans subset_union_left⟩
    obtain ⟨b,o,s⟩ := hV a he hn
    exact ⟨b,o,s.trans subset_union_right⟩
  have hr (h) (eh : Reads C i h) : h ∈ P := by
    rcases ag.pair er ne eh with rfl|rfl <;> simp [P]
  have hp (h) (hh : h ∈ P) : Binary C h ∧ C.outputs 0 ≠ .gate h := by
    rcases mem_insert.mp hh with e|e
    · exact e.symm ▸ ⟨(ag.open1 eg).binary,(ag.open1 eg).out⟩
    rcases mem_insert.mp e with e|e
    · exact e.symm ▸ ⟨(ag.open1 er).binary,(ag.open1 er).out⟩
    obtain ⟨hq,hn⟩ := mem_sdiff.mp e
    exact ⟨(hQ _ hq hn).1,(hQ _ hq hn).2.1⟩
  have hb : boundary C P ⊆ Q := by
    intro y hy
    obtain ⟨⟨x,hx,e⟩,_⟩ := boundary_iff.mp hy
    rcases mem_insert.mp hx with e'|e'
    · subst x
      rw [ag.unique eu _ e]
      exact mem_union_left _ htu
    rcases mem_insert.mp e' with e'|e'
    · subst x
      rw [ar.unique ev _ e]
      exact mem_union_right _ htv
    obtain ⟨hq,hn⟩ := mem_sdiff.mp e'
    exact (hQ _ hq hn).2.2 (mem_users.mpr e)
  have hs : boundary C P ⊆ reserved A := by
    intro y hy
    by_contra hn
    exact (boundary_iff.mp hy).2 (mem_insert_of_mem (mem_insert_of_mem
      (mem_sdiff.mpr ⟨hb hy,hn⟩)))
  have : m ≤ (boundary C P).card+2 := region f ag.mem hc ⟨g,mem_insert_self _ _⟩ hr hp hs
  have := (card_le_card hb).trans (card_union_le U V)
  omega

theorem survives (f : Rigid A) (hi : i ∈ selected A)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hm : 2*(k+1)^t+2 < m) :
    ∃ g, Reads C i g ∧ ∃ h ∈ outer A k t, Feeds C g h := by
  have st := retained hi
  obtain ⟨g,r,ne,eg,er⟩ := st.pair
  exact two_survive f (Arm.of_stem f.toFrame st eg) (Arm.of_stem f.toFrame st er)
    (mem_union_left _ (mem_first.mpr ⟨i,hi,eg⟩))
    (mem_union_left _ (mem_first.mpr ⟨i,hi,er⟩)) ne hc hm

end QGCT.Quantum.Escape
