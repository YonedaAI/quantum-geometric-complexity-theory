module

public import QGCT.Quantum.BranchReverse
public import QGCT.Quantum.TowerReady

/-!
# Counting internal uses of direct readers and merges
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h q : Fin C.size} {Y : Finset (Fin C.size)} {e : ℕ}
    {U V M : Finset (Fin C.size)} {r s : Fin C.size} {τ : ℕ}

open scoped Classical

/-- Restrict the two slot counts to a set V of gates and a disjoint
set U of direct readers whose users outside the direct readers all
stay inside V. No uniqueness of the users of a merge is needed. -/
lemma Regular.internal (a : D.Regular k P X Y) (hu : U ⊆ D.frontline k X Y)
    (hv : V ⊆ D.rest k X Y)
    (hh : ∀ g ∈ U ∪ V, ∀ q ∈ D.rest k X Y, Wire.gate g ∈ (D.form q).deps → q ∈ V) :
    2*U.card ≤ 3*V.card := by
  let M := V.filter fun g => 1 < (D.contacts U g).card
  have directs (g) (hg : g ∈ U) : ∃ q ∈ V, Wire.gate g ∈ (D.form q).deps := by
    obtain ⟨q,hq,he⟩ := a.directs (hu hg)
    exact ⟨q,hh _ (mem_union_left _ hg) _ hq he,he⟩
  have hs : U ⊆ V.biUnion (D.contacts U) := by
    intro g hg
    obtain ⟨q,hq,he⟩ := directs _ hg
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hg,he⟩⟩
  have hi : U.card ≤ V.card + M.card := by
    refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ g ∈ V, (1 + if 1 < (D.contacts U g).card then 1 else 0) :=
        sum_le_sum fun g _ => by have := D.contacts_size U g; split <;> omega
      _ = _ := by simp [sum_add_distrib,M]
  have h₁ : Disjoint U M :=
    disjoint_left.mpr fun _ hg hm => (mem_sdiff.mp (hv (mem_filter.mp hm).1)).2 (hu hg)
  have h₂ : (U ∪ M).image Wire.gate ⊆ V.biUnion (fun g => (D.form g).deps) := by
    apply image_subset_iff.mpr
    intro g hg
    apply mem_biUnion.mpr
    rcases mem_union.mp hg with h|h
    · exact directs _ h
    obtain ⟨hr,hc⟩ := mem_filter.mp h
    obtain ⟨r,hr',s,hs',ne⟩ := one_lt_card.mp hc
    obtain ⟨hr',he⟩ := mem_filter.mp hr'
    obtain ⟨hs',he'⟩ := mem_filter.mp hs'
    obtain ⟨q,hq,h⟩ := a.merged (hv hr) (hu hr') (hu hs') ne he he'
    exact ⟨q,hh _ (mem_union_right _ hr) _ hq h,h⟩
  have h := (card_le_card h₂).trans (Scope.Masking.Anchors.union_cost
    fun g _ => (D.form g).card_deps)
  have h₄ : Function.Injective (Wire.gate : Fin C.size → Wire n C.size) :=
    fun _ _ e => Wire.gate.inj e
  rw [card_image_of_injective _ h₄,card_union_of_disjoint h₁] at h
  omega

lemma Regular.chamber_two (a : D.Regular k P X Y) (τ : ℕ) :
    2*(D.trapped k X Y τ).card ≤ 3*(D.chamber k X Y τ).card := by
  apply a.internal sdiff_subset (D.chamber_sub _ _ _ _)
  intro g hg q hq he
  have hx : q ∈ D.exits g := mem_filter.mpr ⟨(mem_sdiff.mp hq).1,he⟩
  rcases mem_union.mp hg with h|h
  · by_contra hn
    obtain ⟨hf,ht⟩ := mem_sdiff.mp h
    exact ht (mem_filter.mpr ⟨hf,_,mem_sdiff.mpr ⟨hq,hn⟩,hx⟩)
  exact chamber_closed h hx hq

theorem Escapes.branches (a : D.Escapes k P X Y τ) :
    11*(D.selected k X Y).card ≤ 3*D.live.card + 8*(D.singles k X Y).card +
      5*(D.heavy k).card + 3*(D.rim k X Y τ).card + 3 := by
  have h₁ := a.leaves
  have h₂ := a.outer
  have h₃ := a.chamber_two τ
  have h₄ := a.double_count
  have h₅ : (D.doubles k X Y).card + (D.singles k X Y).card =
      (D.selected k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₆ : (D.exterior k X Y τ).card + (D.chamber k X Y τ).card =
      (D.rest k X Y).card := card_sdiff_add_card_eq_card (D.chamber_sub _ _ _ _)
  have h₇ : (D.trapped k X Y τ).card + (D.leaving k X Y τ).card =
      (D.frontline k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₈ : (D.rest k X Y).card + (D.frontline k X Y).card =
      D.live.card := card_sdiff_add_card_eq_card (D.front_sub _ _ _)
  omega

end QGCT.Quantum.Residual.Frame
