module

public import QGCT.Quantum.EscapeSurvival

/-!
# The second reader must escape when the first shares its input

The shared gate need not be reserved. Use the other low-use input as a boundary control acting directly on the tested coordinate. A surviving route through the shared gate alone cannot suffice.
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


theorem one_survives (f : Rigid A) (a : Arm A i r) (dr : r ∈ reserved A)
    (eg : Reads C i g) (ne : r ≠ g) (ej : Reads C j g) (nji : j ≠ i) (lj : Low C j)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hm : 2*(k+1)^t+2 < m) :
    ∃ h ∈ outer A k t, Feeds C r h := by
  obtain ⟨u,hu,eu⟩ := Pivotal.use_available f r dr
  by_cases ku : u ∈ layer A k t
  swap
  · exact ⟨u,mem_sdiff.mpr ⟨hu,ku⟩,eu⟩
  obtain ⟨Q,htu,hQ,cQ⟩ := envelope (mem_union_right _ ku)
  let P := insert r ((Q \ reserved A).erase g)
  have hg : g ∉ P := by simp [P,ne.symm]
  have he (p) (hp : Reads C i p) : p ∈ P ∨ p ∈ ({g} : Finset _) := by
    rcases a.pair eg ne hp with rfl | rfl <;> simp [P]
  have hp (h) (hh : h ∈ P) : Binary C h ∧ C.outputs 0 ≠ .gate h := by
    rcases mem_insert.mp hh with e|e
    · exact e.symm ▸ ⟨(a.open1 a.reads).binary,(a.open1 a.reads).out⟩
    obtain ⟨hq,hn⟩ := mem_sdiff.mp (mem_erase.mp e).2
    exact ⟨(hQ _ hq hn).1,(hQ _ hq hn).2.1⟩
  have hb : boundary C P ⊆ Q ∩ reserved A := by
    intro y hy
    obtain ⟨⟨x,hx,e⟩,ey⟩ := boundary_iff.mp hy
    have gy : y ≠ g := by
      rintro rfl
      rcases other eg ej (fun h => nji (Wire.input.inj h.symm)) e with h|h <;> contradiction
    have hyQ : y ∈ Q := by
      rcases mem_insert.mp hx with e'|e'
      · subst x
        rw [a.unique eu _ e]
        exact htu
      obtain ⟨hq,hn⟩ := mem_sdiff.mp (mem_erase.mp e').2
      exact (hQ _ hq hn).2.2 (mem_users.mpr e)
    exact mem_inter.mpr ⟨hyQ,Classical.byContradiction fun hn => ey (mem_insert_of_mem
      (mem_erase.mpr ⟨gy,mem_sdiff.mpr ⟨hyQ,hn⟩⟩))⟩
  have hs (h) (hh : h ∈ ({g} : Finset _)) :
      h ∉ P ∧ Reads C i h ∧ Binary C h ∧ ∃ j, j ≠ i ∧ Reads C j h ∧ Low C j := by
    obtain rfl := mem_singleton.mp hh
    exact ⟨hg,eg,(a.open1 eg).binary,j,nji,ej,lj⟩
  have hd : m ≤ (boundary C P ∪ {g}).card+2 :=
    intercepted f a.mem hc ⟨r,mem_insert_self _ _⟩ he hp (hb.trans inter_subset_right) hs
  have := card_union_le (boundary C P) {g}
  have : (boundary C P).card ≤ Q.card := card_le_card (hb.trans inter_subset_left)
  have := card_singleton g
  have := pow_pos (by omega : 0 < k+1) t
  omega

end QGCT.Quantum.Escape
