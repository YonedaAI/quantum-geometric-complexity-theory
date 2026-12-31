module

public import QGCT.Gap.FullGates

/-!
# Elimination by semantic restriction

All gates reading a forced wire can be removed simultaneously.
If a primary is read only by a single negation, reorient that
primary and remove the negation without restricting any input.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {I : Finset (Bit n)} {D : Finset (Node n)} {g : Node n}
  {u v f : Bit n} {a : Bool} {τ : BitString n → BitString n}

def Node.map (τ : BitString n → BitString n) : Node n → Node n
  | .flip t => .flip (t ∘ τ)
  | .pair s t w => .pair s (t ∘ τ) (w ∘ τ)

@[simp] theorem Node.out_map (τ : BitString n → BitString n) (g : Node n) :
    (g.map τ).out = g.out ∘ τ := by cases g <;> rfl

theorem Node.args_map (τ : BitString n → BitString n) (g : Node n) :
    (g.map τ).args = g.args.image (fun v => v ∘ τ) := by
  cases g <;> simp [Node.map,Node.args]

def Forced (τ : BitString n → BitString n) (u : Bit n) := Fixed (u ∘ τ)
def lost (D : Finset (Node n)) (τ : BitString n → BitString n) :=
  D.filter fun g => ∃ u ∈ g.args, Forced τ u

def project (D : Finset (Node n)) (τ : BitString n → BitString n) :=
  (D \ lost D τ).image (Node.map τ)

theorem Restrict.forced (ht : Restrict I u a τ) : Forced τ u :=
  ⟨a,funext ht.force⟩

theorem Forced.lost (h : Forced τ v) (hg : g ∈ D) (hv : v ∈ g.args) :
    g ∈ Full.lost D τ := mem_filter.mpr ⟨hg,v,hv,h⟩

theorem project_card (D : Finset (Node n)) (τ : BitString n → BitString n) :
    (project D τ).card + (lost D τ).card ≤ D.card :=
  (Nat.add_le_add_right card_image_le _).trans (card_sdiff_add_card_eq_card
    (show lost D τ ⊆ D from filter_subset _ _)).le

theorem Restrict.span (ht : Restrict I u a τ) (hf : f ∈ Span I D) :
    f ∘ τ ∈ Span (I.erase u) (project D τ) := by
  intro S hs
  change f ∈ {v | v ∘ τ ∈ S}
  apply hf
  constructor
  · intro w hw
    change w ∘ τ ∈ S
    apply hs.start
    rcases hw with hw | ⟨b,rfl⟩
    · by_cases he : w = u
      · subst w
        exact Or.inr ht.forced
      rw [show w ∘ τ = w from funext (ht.preserve w hw he)]
      exact Or.inl (mem_erase.mpr ⟨he,hw⟩)
    exact Or.inr ⟨b,rfl⟩
  intro b hb hu
  change b.out ∘ τ ∈ S
  rw [← Node.out_map]
  have ha : ∀ v ∈ (b.map τ).args, v ∈ S := by
    rw [Node.args_map]
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact hu w hw
  by_cases h : b ∈ lost D τ
  · obtain ⟨w,hw,hf'⟩ := (mem_filter.mp h).2
    have he : w ∘ τ ∈ (b.map τ).args := by rw [Node.args_map]; exact mem_image_of_mem _ hw
    exact (simplify he hf').elim (fun ht' => hs.start _ (Or.inr ht')) (ha _)
  exact hs.step _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hb,h⟩)) ha

theorem switch_span (hf : f ∈ Span I D) (hne : f ≠ u)
    (ho : ∀ g ∈ D, u ∈ g.args → g = .flip u) :
    f ∈ Span (switch I u) (D.erase (.flip u)) := by
  let T := Span (switch I u) (D.erase (.flip u))
  have he : f ∈ insert u T := by
    apply hf
    constructor
    · intro w hw
      by_cases h : w = u
      · subst w
        exact Set.mem_insert _ _
      apply Set.mem_insert_of_mem
      apply start
      exact hw.imp_left fun hv => mem_insert_of_mem (mem_erase.mpr ⟨h,hv⟩)
    intro b hb ha
    apply Set.mem_insert_of_mem
    by_cases hu : b = .flip u
    · subst b
      exact start (Or.inl (mem_insert_self _ _))
    apply step (mem_erase.mpr ⟨hu,hb⟩)
    intro v hv
    exact (Set.mem_insert_iff.mp (ha _ hv)).resolve_left
      (fun he => hu (ho b hb (he ▸ hv)))
  exact (Set.mem_insert_iff.mp he).resolve_left hne

end QGCT.Gap.Slices.Full
