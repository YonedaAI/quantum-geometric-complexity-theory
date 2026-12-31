module

public import QGCT.Quantum.BranchPolarity

/-!
# Eliminating eight gates by restricting the downstream controls

If both users of a merge return to raw readers, their polarities
must match the merge. Forcing their raw inputs then pays for four
readers, a further gate and three newly unused ancestors.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b : Bool}
    {Y H : Finset (Fin C.size)} {T : Finset (Fin n)} {d e : ℕ} {r s t l : Fin C.size}
    {W : Finset (Fin C.size)}

open scoped Classical

namespace Join

variable (J : D.Join k P X Y i j g r h s q b)
    {α β : Fin n}

include J

theorem reverse (a : D.exhausted P X Y) (d : D.independent k X Y)
    (hu : u ∈ D.exits q) (hv : v ∈ D.exits q) (ne : u ≠ v)
    (hy : α ∈ D.selected k X Y) (hr : D.Twins α u t)
    (hz : β ∈ D.selected k X Y) (hs : D.Twins β v l) : False := by
  have h₀ := J.toRules
  have h₁ := J.control hu hv ne (front_of_twins hz hs) hy hr
  have h₂ := J.control hv hu ne.symm (front_of_twins hy hr) hz hs
  have hn := J.distinct_controls hy hr h₁ h₂ ne
  let T : Finset (Fin n) := {α,β}
  have hx : T ⊆ D.doubles k X Y := insert_subset (double_of_twins hy hr)
    (singleton_subset_iff.mpr (double_of_twins hz hs))
  have hc : T.card = 2 := by simp [T,hn]
  have hα : α ∈ T := mem_insert_self _ _
  have hβ : β ∈ T := mem_insert_of_mem (mem_singleton_self _)
  have hfx := h₁.force h₀ (D.raw P (!b) hα)
  have hfy := h₂.force h₀ (D.raw P (!b) hβ)
  have hix : i ∉ T := by simp [T,J.other_label hu hr,J.other_label hv hs]
  have hjx : j ∉ T := by simp [T,J.swap.other_label hu hr,J.swap.other_label hv hs]
  have ng := d.absent hx J.left J.first hix
  have nh := d.absent hx J.right J.second hjx
  obtain ⟨w,hw⟩ := h₀.exit (J.safe.step hu).clear
  have hwr := h₀.external (front_of_twins hy hr) hw
  have hwq := (exit_lt hu).trans (exit_lt hw)
  have hM : D.marks T ⊆ D.frontline k X Y := by
    intro e he
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨i,hx hi,h⟩
  have hwM := mt (@hM w) (mem_sdiff.mp hwr).2
  have hqM := mt (@hM q) (mem_sdiff.mp J.remaining).2
  have hgq := exit_lt J.site.left
  have hhq := exit_lt J.site.right
  refine a.prune (T:=T) (H:=insert w (D.marks T)) (W:={g,h}) (b:=!b)
    (fun _ h => active_selected (mem_sdiff.mp (hx h)).1)
    (disjoint_right.mpr fun _ h => unassigned (mem_sdiff.mp (hx h)).1) (by omega)
    ?_ J.safe.clear (by simp [hwq.ne,hqM]) ?_ ?_ ?_ ?_ ?_
  · apply insert_subset (h₀.earn ((J.safe.step hu).step hw).clear hw hfx (by decide))
    intro e he
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp he
    exact h₀.direct (safe_reader (mem_sdiff.mp (hx hi)).1 h).clear h hi (!b)
  · intro e he
    rcases mem_insert.mp he with rfl|he
    · exact ⟨(safe_reader J.left J.first.first).clear,h₀.only_exit J.left J.first J.site.left⟩
    obtain rfl := mem_singleton.mp he
    exact ⟨(safe_reader J.right J.second.first).clear,h₀.only_exit J.right J.second J.site.right⟩
  · simp [disjoint_insert_right,hgq.ne,hhq.ne,(hgq.trans hwq).ne,(hhq.trans hwq).ne,ng,nh]
  · rw [J.two_users hu hv ne]
    exact insert_subset (mem_insert_of_mem (mem_biUnion.mpr ⟨_,hα,hr.first⟩))
      (singleton_subset_iff.mpr (mem_insert_of_mem (mem_biUnion.mpr ⟨_,hβ,hs.first⟩)))
  · rw [J.two_users hu hv ne]
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact hfx
    exact mem_singleton.mp he ▸ hfy
  have hm := d.count hx
  rw [card_insert_of_notMem hwM]
  simp only [card_pair J.gj]
  omega

theorem beyond (a : D.exhausted P X Y) (d : D.independent k X Y) :
    ∃ t ∈ D.rest k X Y, Wire.gate q ∈ (D.form t).deps := by
  by_contra! h
  have hf (u) (hu : u ∈ D.exits q) : u ∈ D.frontline k X Y := by
    by_contra he
    exact h _ (mem_sdiff.mpr ⟨live_exit hu,he⟩) (feeds hu)
  obtain ⟨u,hu⟩ := J.toRules.exit J.safe.clear
  obtain ⟨α,hα,t,ht⟩ := front (hf _ hu)
  have hs : ∃ v ∈ D.exits q, u ≠ v := by
    by_contra! hn
    exact J.toRules.private_source hα ht (Subset.antisymm
      (fun _ h => mem_singleton.mpr (hn _ h).symm) (singleton_subset_iff.mpr hu))
  obtain ⟨v,hv,ne⟩ := hs
  obtain ⟨β,hβ,l,hl⟩ := front (hf _ hv)
  exact J.reverse a d hu hv ne hα ht hβ hl

end Join

lemma exhausted.separated (a : D.exhausted P X Y) (d : D.independent k X Y) :
    D.Separated k P X Y := ⟨d,fun J => J.beyond a d⟩

end QGCT.Quantum.Residual.Frame
