module

public import QGCT.Quantum.BranchForward
public import QGCT.Quantum.CanopyDense

/-!
# Forced polarities on both sides of an internal merge
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {r s t : Fin C.size}

open scoped Classical

namespace Join

variable (J : D.Join k P X Y i j g r h s q b)
    {α β : Fin n}

include J

lemma control (hu : u ∈ D.exits q) (hv : v ∈ D.exits q) (ne : u ≠ v)
    (hf : v ∈ D.frontline k X Y) (hy : α ∈ D.selected k X Y) (hr : D.Twins α u t) :
    D.Pair u (!b) (.input α) (.gate q) := by
  have a := J.toRules
  obtain ⟨c,hc⟩ := a.two (J.safe.step hu).clear.mass hr.first hu (by simp)
  by_cases he : c = b
  · subst c
    have fx := hc.swap.force a J.fixed
    obtain ⟨w,hw⟩ := a.exit (J.safe.step hu).clear
    have ht := a.earn ((J.safe.step hu).step hw).clear hw fx (by decide)
    rw [J.seven hu hv ne] at ht
    have hn := (mem_sdiff.mp (a.external (front_of_twins hy hr) hw)).2
    have hl := (exit_lt hu).trans (exit_lt hw)
    have h₁ := front_of_twins J.left J.first.swap
    have h₂ := front_of_twins J.right J.second.swap
    simp [(exit_lt hw).ne',ne_of_mem_of_not_mem hf hn |>.symm,
      ((exit_lt J.site.left).trans hl).ne',((exit_lt J.site.right).trans hl).ne',
      (ne_of_mem_of_not_mem h₁ hn).symm,(ne_of_mem_of_not_mem h₂ hn).symm,hl.ne'] at ht
  have hbc : c = !b := by cases b <;> cases c <;> simp_all
  exact hbc ▸ hc

lemma other_label (hu : u ∈ D.exits q) (hr : D.Twins α u t) :
    i ≠ α := by
  intro he
  subst α
  have h := hr.first
  rw [J.toRules.twins J.left J.first] at h
  exact J.outside_initial hu (by simp only [mem_insert,mem_singleton] at h ⊢; tauto)

lemma distinct_controls (hy : α ∈ D.selected k X Y) (hr : D.Twins α u t)
    (hy' : D.Pair u (!b) (.input α) (.gate q))
    (hz' : D.Pair v (!b) (.input β) (.gate q)) (ne : u ≠ v) :
    α ≠ β := by
  intro he
  subst β
  have h : D.Twins α u v := ⟨hr.first,hz'.left,ne⟩
  obtain ⟨_,h'⟩ := J.toRules.other hy h hy'
  have := h'.bit hz'
  cases b <;> cases this

end Join

namespace independent

variable (a : D.independent k X Y)

include a

lemma single (hi : i ∈ D.doubles k X Y) (hj : j ∈ D.doubles k X Y)
    (hg : g ∈ D.readers (.input i)) (hh : g ∈ D.readers (.input j)) : i = j := by
  obtain ⟨_,ht⟩ := twins_of_double hi hg
  obtain ⟨_,hu⟩ := twins_of_double hj hh
  exact a (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 ht hu

lemma count (ht : T ⊆ D.doubles k X Y) :
    2*T.card ≤ (D.marks T).card := by
  let F := fun i => D.readers (.input i)
  have hp : Set.PairwiseDisjoint ↑T F := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ h h' => ne (a.single (ht hi) (ht hj) h h')
  change _ ≤ (T.biUnion F).card
  rw [card_biUnion hp]
  calc
    _ = ∑ _ ∈ T, 2 := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun _ hi => show 1 < (F _).card from
      lt_of_not_ge fun h => (mem_sdiff.mp (ht hi)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (ht hi)).1,h⟩)

lemma absent (ht : T ⊆ D.doubles k X Y) (hi : i ∈ D.selected k X Y)
    (hr : D.Twins i g r) (hn : i ∉ T) : g ∉ D.marks T := by
  intro h
  obtain ⟨j,hj,hg⟩ := mem_biUnion.mp h
  exact hn ((a.single (ht hj) (double_of_twins hi hr) hg hr.first) ▸ hj)

end independent

end QGCT.Quantum.Residual.Frame
