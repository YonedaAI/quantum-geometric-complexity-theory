module

public import QGCT.Quantum.PairedHandled

/-!
# Controlling an exit at the successor of a reader
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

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

variable {d u y : Fin C.size} {l : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

include f hc

theorem enclosed (hi : i ∈ arcInputs m) (he : P.Nonempty)
    (hr : ∀ g, Reads C i g → g ∈ P)
    (hp : ∀ g ∈ P, Binary C g ∧ C.outputs 0 ≠ .gate g)
    (hb : ∀ g ∈ boundary C P, Binary C g ∧ ∃ j, Reads C j g ∧ Low C j) :
    m ≤ (boundary C P).card+2 := by
  obtain ⟨d,hd⟩ := he
  let : Nonempty (Fin C.size) := ⟨d⟩
  let : Nonempty (Fin (m*m)) := ⟨i⟩
  let B := boundary C P
  have info (g) (hg : g ∈ B) : ∃ j r, j ≠ i ∧ Low C j ∧ r ∈ P ∧
      Pair C g (.input j) (.gate r) := by
    obtain ⟨⟨r,er,es⟩,hn⟩ := boundary_iff.mp hg
    obtain ⟨bg,j,ej,lj⟩ := hb g hg
    exact ⟨j,r,fun h => hn (hr _ (h ▸ ej)),lj,er,bg.both ej es (by simp)⟩
  choose! t p hn hl hin hpair using info
  let D : Barrier C i P B := {
    label := t
    parent := fun g => .gate (p g)
    raw := fun g e => Or.inl (hr g e)
    not_target := fun {_} => hn _
    mono := fun g hg => (hp _ hg).1
    exit := fun r er g e ng => boundary_iff.mpr ⟨⟨r,er,e⟩,ng⟩
    outside := fun _ h => (boundary_iff.mp h).2
    inside := fun g hg => Or.inr ⟨p g,hin g hg,rfl⟩
    pair := hpair
    limit := fun g hg r er ne e _ h => (hl g hg).limit (hpair _ hg).left
      (e.symm ▸ (hpair r er).left) ne h
  }
  cases eq : C.outputs 0 with
  | input j =>
    obtain ⟨_,_,hv,_⟩ := f.normal.shift d (hp _ hd).1.pos false
    have hne := hv.output
    rw [eq] at hne
    exact (hne (hv.inputs j)).elim
  | gate g => exact D.exits hi hc eq (fun eg => (hp _ eg).2 eq)

include ht in
theorem other_escapes (a : Arm A i r) (b : Arm A i d)
    (dr : r ∈ reserved A) (ne : r ≠ d)
    (e : Feeds C d g) (hj : Reads C j g) (lj : Low C j) :
    ∃ h ∈ outer A k t, Feeds C r h := by
  obtain ⟨u,hu,eu⟩ := Pivotal.use_available f r dr
  by_cases ku : u ∈ Escape.layer A k t
  swap
  · exact ⟨u,mem_sdiff.mpr ⟨hu,ku⟩,eu⟩
  obtain ⟨Q,htu,hQ,cQ⟩ := envelope (mem_union_right _ ku)
  let P := insert r (insert d (Q \ reserved A))
  have hr (h) (eh : Reads C i h) : h ∈ P := by
    rcases a.pair b.reads ne eh with rfl|rfl <;> simp [P]
  have hp (h) (hh : h ∈ P) : Binary C h ∧ C.outputs 0 ≠ .gate h := by
    rcases mem_insert.mp hh with eq|hh
    · subst h
      exact ⟨(a.open1 a.reads).binary,(a.open1 a.reads).out⟩
    rcases mem_insert.mp hh with eq|hh
    · subst h
      exact ⟨(b.open1 b.reads).binary,(b.open1 b.reads).out⟩
    obtain ⟨hq,hn⟩ := mem_sdiff.mp hh
    exact ⟨(hQ _ hq hn).1,(hQ _ hq hn).2.1⟩
  have hs : boundary C P ⊆ insert g (Q ∩ reserved A) := by
    intro y hy
    obtain ⟨⟨x,hx,ex⟩,ny⟩ := boundary_iff.mp hy
    by_cases n : y = g
    · exact mem_insert.mpr (Or.inl n)
    have h : y ∈ Q := by
      rcases mem_insert.mp hx with eq|hx
      · subst x
        rw [a.unique eu _ ex]
        exact htu
      rcases mem_insert.mp hx with eq|hx
      · subst x
        exact (n (b.unique e _ ex)).elim
      obtain ⟨hq,hn⟩ := mem_sdiff.mp hx
      exact (hQ _ hq hn).2.2 (mem_users.mpr ex)
    exact mem_insert_of_mem (mem_inter.mpr ⟨h,Classical.byContradiction fun hn =>
      ny (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨h,hn⟩)))⟩)
  have hb (x) (hx : x ∈ boundary C P) : Binary C x ∧ ∃ l, Reads C l x ∧ Low C l := by
    rcases mem_insert.mp (hs hx) with rfl|hh
    · exact ⟨(b.clear.gate e).binary,j,hj,lj⟩
    obtain ⟨l,v⟩ := Reclaim.arm f (mem_inter.mp hh).2
    exact ⟨(v.open1 v.reads).binary,l,v.reads,low v⟩
  have : m ≤ (boundary C P).card+2 := Paired.enclosed f hc a.mem ⟨r,mem_insert_self _ _⟩ hr hp hb
  have := (card_le_card hs).trans (card_insert_le _ _)
  have : (Q ∩ reserved A).card ≤ Q.card := card_le_card inter_subset_left
  have := pow_pos (by omega : 0 < k+1) t
  omega

end QGCT.Quantum.Paired
