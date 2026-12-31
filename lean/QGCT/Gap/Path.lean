module

public import QGCT.Gap.Net

/-!
# Paths before the first shared use

An event with a single possible input source propagates along edges from
that source. Examples include a change between two input rows, and a
transition from true to false. Along a path before the first shared use,
every downstream occurrence of the event requires it at the path end.
A sibling entering the next gate cannot carry the event.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Net

open scoped Classical
open Finset

variable {α : Type} [DecidableEq α]

variable {I : Finset α} {R : α → α → α → Prop} {P : Net I R} {v x y z r : α} {A : α → Prop}

structure Origin (P : Net I R) (v : α) (A : α → Prop) : Prop where
  input : ∀ u ∈ I, A u → u = v
  gate : ∀ u ∈ P.gates, A u → ∃ w ∈ P.args u, A w

structure Unique (P : Net I R) (x y : α) : Prop where
  gate : y ∈ P.gates
  edge : x ∈ P.args y
  only : ∀ z ∈ P.gates, x ∈ P.args z → z = y

/-- The set of preceding vertices can send information outside itself
only through the endpoint `x`. -/
structure Corridor (P : Net I R) (v x : α) where
  before : Finset α
  endpoint : x ∈ P.all
  segment : x ∈ P.gates ∨ before = ∅
  start : v ∈ insert x before
  lower : ∀ u ∈ before, P.rank u < P.rank x
  exit : ∀ u ∈ before, ∀ z ∈ P.gates, u ∈ P.args z → z = x ∨ z ∈ before

namespace Corridor

def beginAt (P : Net I R) (hv : v ∈ I) : Corridor P v v :=
  ⟨∅, P.inp hv, Or.inr rfl, mem_insert_self _ _, by simp, by simp⟩

def step (h : Corridor P v x) (e : P.Unique x y) : Corridor P v y where
  before := insert x h.before
  endpoint := P.node e.gate
  segment := Or.inl e.gate
  start := mem_insert_of_mem h.start
  lower := by
    intro u hu
    have hl := P.lower e.gate e.edge
    rcases mem_insert.mp hu with rfl | hu
    · exact hl
    · exact (h.lower u hu).trans hl
  exit := by
    intro u hu z hz hu'
    rcases mem_insert.mp hu with rfl | hu
    · exact Or.inl (e.only z hz hu')
    exact Or.inr (mem_insert.mpr (h.exit _ hu z hz hu'))

/-- Take a minimum-rank active vertex outside the preceding path. -/
theorem forces (h : Corridor P v x) (ha : P.Origin v A)
    (hz : z ∈ P.all) (hu : A z) (hn : z ∉ h.before) :
    A x ∧ P.rank x ≤ P.rank z := by
  let D := P.all.filter (fun w => A w ∧ w ∉ h.before)
  have hm : z ∈ D := mem_filter.mpr ⟨hz, hu, hn⟩
  obtain ⟨w, hw, hl⟩ := D.exists_min_image P.rank ⟨z, hm⟩
  obtain ⟨hw', ha', hn'⟩ := mem_filter.mp hw
  have he : w = x := by
    rcases P.mem_all.mp hw' with hi | hg
    · have hv := ha.input w hi ha'
      exact (mem_insert.mp (show w ∈ insert x h.before by rw [hv]; exact h.start)).resolve_right hn'
    obtain ⟨u, he, hu⟩ := ha.gate w hg ha'
    by_cases hm' : u ∈ h.before
    · exact (h.exit _ hm' _ hg he).resolve_right hn'
    exact False.elim ((P.lower hg he).not_ge (hl u
      (mem_filter.mpr ⟨P.source hg he, hu, hm'⟩)))
  exact he ▸ And.intro ha' (hl z hm)

theorem root (h : Corridor P v x) (ht : P.Trimmed r) (ha : P.Origin v A)
    (hr : A r) : A x := by
  have hn : r ∉ h.before := by
    rcases h.segment with hg | he
    · exact fun hi => (h.lower r hi).not_ge (ht.maximal hg)
    · simp [he]
  exact (h.forces ha ht.output hr hn).1

theorem sibling (h : Corridor P v x) (e : P.Unique x y)
    (hz : z ∈ P.args y) (hne : z ≠ x) (ha : P.Origin v A) : ¬ A z := by
  intro hu
  have hl := P.lower e.gate hz
  have hn : z ∉ (h.step e).before := by
    intro hz'
    have hb := (mem_insert.mp hz').resolve_left hne
    rcases h.exit z hb _ e.gate hz with he | he
    · exact (P.lower e.gate e.edge).ne (congrArg P.rank he.symm)
    · exact (h.lower _ he).not_ge (P.lower e.gate e.edge).le
  exact hl.not_ge ((h.step e).forces ha (P.source e.gate hz) hu hn).2

end Corridor

end QGCT.Gap.Net
