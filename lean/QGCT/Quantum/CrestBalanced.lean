module

public import QGCT.Quantum.CrestReturns

/-!
# Eliminating two first merges with a common terminal
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {d e : ℕ} {U : Finset (Fin C.size)} {r t : Fin C.size}

open scoped Classical

namespace Small

variable (a : D.Small k P X Y U {q,u,v})

include a

lemma top_size (hqu : q < u) (huv : u < v) (hs : D.Clear Y v) :
    2 ≤ (D.perimeter k X Y {q,u,v}).card := by
  refine a.end_count (v:=v) (by simp) ?_ hs
  intro r hr
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl <;> omega

lemma top_late (hqu : q < u) (huv : u < v) (hg : g ∈ U) : g < v := by
  refine a.early ?_ hg
  intro r hr
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl <;> omega

lemma top_direct (hqu : q < u) (huv : u < v) : D.exits v ⊆ D.frontline k X Y := by
  refine a.terminal (by simp) ?_
  intro r hr
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl <;> omega

lemma top_clear (hqu : q < u) (huv : u < v) : Disjoint (D.exits v) U :=
  disjoint_right.mpr fun _ hg h => (a.top_late hqu huv hg).not_ge (exit_lt h).le

lemma balanced_return (hqu : q < u) (huv : u < v)
    (hq : D.Root k P X Y U q b) (hu : D.Root k P X Y U u b)
    (hv : D.Pair v (!b) (.gate q) (.gate u)) :
    Disjoint (D.exits v) (D.marks (D.origins k X Y U)) := by
  refine disjoint_left.mpr ?_
  intro r hr he
  obtain ⟨i,hi,hr'⟩ := mem_biUnion.mp he
  obtain ⟨hi,g,hg,hg'⟩ := mem_filter.mp hi
  have ht : D.Twins i g r := ⟨hg',hr',ne_of_mem_of_not_mem hg
    (disjoint_left.mp (a.top_clear hqu huv) hr)⟩
  obtain ⟨t,ht',ht''⟩ := a.next hg
  have h : t ∈ D.exits g := by simp [ht'']
  simp only [mem_insert,mem_singleton] at ht'
  rcases ht' with rfl|rfl|rfl
  · exact hq.prevent a.toBasin hv (Or.inl (by simp)) hi ht (Or.inl h) hr
  · exact hu.prevent a.toBasin hv.swap (Or.inl (by simp)) hi ht (Or.inl h) hr
  exact hq.prevent a.toBasin hv (Or.inl (by simp)) hi ht (Or.inr h) hr

lemma balanced {d : Bool} (hqu : q < u) (huv : u < v)
    (hq : D.Root k P X Y U q b) (hu : D.Root k P X Y U u c)
    (hv : D.Pair v d (.gate q) (.gate u)) : False := by
  have ht := a.top_direct hqu huv
  have eq := hq.terminal a.toRegular hv ht
  have eq' := hu.terminal a.toRegular hv.swap ht
  have h : c = b := by simpa using eq'.symm.trans eq
  subst c
  subst d
  let F := D.perimeter k X Y {q,u,v}
  have hm : Basin.homogeneous D {q,u,v} b := by
    intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl|rfl
    · exact hq.color
    · exact hu.color
    exact ⟨_,_,hv⟩
  have hs := (hq.safe.step hv.left).clear
  refine a.contradiction_of_tree hm ?_ ?_ ?_ (a.top_size hqu huv hs) ?_ ?_
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl|rfl
    · exact hq.safe.clear
    · exact hu.safe.clear
    exact hs
  · intro g hg
    simp only [mem_insert,mem_singleton] at hg
    rcases hg with rfl|rfl|rfl
    · exact Holds.weaken hq.fixed (by decide)
    · exact Holds.weaken hu.fixed (by decide)
    exact hv.constant a.toRules hq.fixed hu.fixed
  · apply disjoint_left.mpr
    intro g hg he
    obtain ⟨r,hr,h⟩ := mem_biUnion.mp (mem_inter.mp hg).2
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact disjoint_left.mp (hq.stays a.toBasin hm) h he
    · exact disjoint_left.mp (hu.stays a.toBasin hm) h he
    exact disjoint_left.mp (a.top_clear hqu huv) h he
  · have hl := a.balanced_return hqu huv hq hu hv
    have h₁ : F ∩ D.marks (D.origins k X Y U) ⊆ D.exits q \ {v} ∪ (D.exits u \ {v}) := by
      intro g hg
      obtain ⟨hg,he⟩ := mem_inter.mp hg
      obtain ⟨hf,hg⟩ := mem_inter.mp hg
      obtain ⟨r,hr,h⟩ := mem_biUnion.mp hg
      have hn : g ∉ ({v} : Finset _) := by
        intro e
        exact (mem_sdiff.mp (a.middle (show v ∈ ({q,u,v} : Finset _) by simp))).2
          (mem_singleton.mp e ▸ hf)
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl|rfl
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hn⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,hn⟩)
      exact (disjoint_left.mp hl h he).elim
    refine (card_le_card h₁).trans ((card_union_le _ _).trans ?_)
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr (show v ∈ D.exits q from hv.left)),
      card_sdiff_of_subset (singleton_subset_iff.mpr (show v ∈ D.exits u from hv.right)),card_singleton]
    have := hq.extra hv.left
    have := hu.extra hv.right
    omega
  intro _ g hg i w hp t hleaf
  obtain ⟨hf,he⟩ := mem_inter.mp hg
  obtain ⟨r,hr,h⟩ := mem_biUnion.mp he
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl
  · exact (hq.no_direct a.toRegular hf h hp).elim
  · exact (hu.no_direct a.toRegular hf h hp).elim
  exact (a.top_late hqu huv hleaf).trans (exit_lt h)

end Small

end QGCT.Quantum.Residual.Frame
