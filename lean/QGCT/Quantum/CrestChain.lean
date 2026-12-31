module

public import QGCT.Quantum.CrestBalanced

/-!
# A monochromatic chain allows at most one boundary return
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {y : BitString n} {g h q u v : Fin C.size} {w : Wire n C.size}
    {b : Bool} {Y : Finset (Fin C.size)} {U : Finset (Fin C.size)} {r s t l : Fin C.size}
    {α : Fin n}

open scoped Classical

namespace Small

variable (a : D.Small k P X Y U {q,u,v})

include a

lemma chain_separate (hqu : q < u) (huv : u < v)
    (hq : D.Root k P X Y U q b) (hv : D.Arm k X Y U u v b)
    (hm : Basin.homogeneous D {q,u,v} b) : Disjoint (D.perimeter k X Y {q,u,v}) U := by
  refine disjoint_left.mpr ?_
  intro g hg h
  obtain ⟨t,ht,he⟩ := mem_biUnion.mp (mem_inter.mp hg).2
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact disjoint_left.mp (hq.stays a.toBasin hm) he h
  · obtain ⟨r,hr,hx⟩ := a.next h
    have hr' : r ∈ D.exits g := by simp [hx]
    have lt := (exit_lt he).trans (exit_lt hr')
    simp only [mem_insert,mem_singleton] at hr
    have h' : r = v := by rcases hr with rfl|rfl|rfl <;> omega
    subst r
    exact hv.no_interposed a.toBasin (by simp) h hr' he
  exact disjoint_left.mp (a.top_clear hqu huv) he h

lemma chain_return
    (hq : D.Root k P X Y U q b) (hu : D.Arm k X Y U q u b) (hv : D.Arm k X Y U u v b)
    (hd : Disjoint (D.perimeter k X Y {q,u,v}) U) :
    (D.perimeter k X Y {q,u,v} ∩ D.marks (D.origins k X Y U)).card ≤ 1 := by
  obtain ⟨w,hw,hp⟩ := hu.pair
  obtain ⟨α,t,l,ht,hi,hl,_,hv'⟩ := hv
  have hs : D.perimeter k X Y {q,u,v} ∩ D.marks (D.origins k X Y U) ⊆ {l} := by
    intro r hr
    obtain ⟨hf,hm⟩ := mem_inter.mp hr
    obtain ⟨i,he,hr'⟩ := mem_biUnion.mp hm
    obtain ⟨he,g,hg,hg'⟩ := mem_filter.mp he
    have hn := disjoint_left.mp hd hf
    have hx : D.Twins i g r := ⟨hg',hr',ne_of_mem_of_not_mem hg hn⟩
    obtain ⟨s,hs,hs'⟩ := mem_biUnion.mp (mem_inter.mp hf).2
    have hstep : D.LastStep q u s b := by
      simp only [mem_insert,mem_singleton] at hs
      rcases hs with rfl|rfl|rfl
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      exact Or.inr ⟨_,hv'.swap⟩
    obtain ⟨y,hy,hy'⟩ := a.next hg
    have h : y ∈ D.exits g := by simp [hy']
    have hv : v ∈ D.exits g := by
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl
      · exact (hq.prevent a.toBasin hp hstep he hx (Or.inl h) hs').elim
      · exact (hq.prevent a.toBasin hp hstep he hx (Or.inr h) hs').elim
      exact h
    have hd' := feeds hv
    rw [hv'.deps] at hd'
    have hne := ne_of_mem_of_not_mem hg (disjoint_right.mp a.disjoint (by simp : u ∈ ({q,u,v} : Finset _)))
    have hgt : g = t := by simpa [hne] using hd'
    subst g
    have eq := independent.single a.toRegular.independent he (double_of_twins hi hl) hg' hl.first
    subst i
    rw [a.twins hi hl] at hr'
    exact (mem_insert.mp hr').resolve_left (ne_of_mem_of_not_mem ht hn).symm
  exact (card_le_card hs).trans (by simp)

lemma chain (hqu : q < u) (huv : u < v)
    (hq : D.Root k P X Y U q b) (hu : D.Arm k X Y U q u b) (hv : D.Arm k X Y U u v b) :
    False := by
  obtain ⟨_,_,hu'⟩ := hu.pair
  obtain ⟨_,_,hv'⟩ := hv.pair
  have hm : Basin.homogeneous D {q,u,v} b := by
    intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl|rfl
    · exact hq.color
    · exact ⟨_,_,hu'⟩
    exact ⟨_,_,hv'⟩
  have hd := a.chain_separate hqu huv hq hv hm
  have he := a.chain_return hq hu hv hd
  refine a.contradiction_of_tree hm ?_ ?_ hd (a.top_size hqu huv hv.safe.clear)
    (he.trans (by decide)) (fun h => (by omega : False).elim)
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl|rfl
    · exact hq.safe.clear
    · exact hu.safe.clear
    exact hv.safe.clear
  intro g hg
  have h := hu.fixed a.toRules hq.fixed
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl|rfl|rfl
  · exact Holds.weaken hq.fixed (by decide)
  · exact Holds.weaken h (by decide)
  exact hv.fixed a.toRules h

end Small

end QGCT.Quantum.Residual.Frame
