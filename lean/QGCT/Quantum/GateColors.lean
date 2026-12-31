module

public import QGCT.Quantum.GateBranches

/-!
# Counting components obtained by cutting a set of gates

Mark some gates and cut every edge entering them. Color wires so that
each unmarked gate has the same color as all of its arguments. Process
these gates in topological order. Each gate can merge at most two old
colors, so the number of colors on the marked gates drops by at most one.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Components

private lemma merge {α : Type*} [DecidableEq α] (L : Finset α) (u v : α) :
    ∃ θ : α → α, θ u = θ v ∧ L.card ≤ (L.image θ).card + 1 := by
  let θ := fun x => if x = v then u else x
  have hs : L ⊆ insert v (L.image θ) := by
    intro x hx
    by_cases h : x = v
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem (mem_image.mpr ⟨x, hx, by simp [θ, h]⟩)
  exact ⟨θ, by simp [θ], (card_le_card hs).trans (card_insert_le _ _)⟩

private lemma merge_inputs {α : Type*} [DecidableEq α] (L : Finset α) (d : α)
    {k : ℕ} (hk : k ≤ 2) (v : Fin k → α) :
    ∃ (θ : α → α) (z : α), (∀ a, θ (v a) = z) ∧ L.card ≤ (L.image θ).card + 1 := by
  interval_cases k
  · exact ⟨id, d, fun a => a.elim0, by simp⟩
  · exact ⟨id, v 0, fun a => by rw [Subsingleton.elim a 0]; rfl, by simp⟩
  · obtain ⟨θ, he, h⟩ := merge L (v 0) (v 1)
    exact ⟨θ, θ (v 1), fun a => by
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · exact he
      · rfl, h⟩

variable {n : ℕ} {C : Circuit signature n 1}

def colors (P : Finset (Fin C.size)) (c : Wire n C.size → Wire n C.size) : Finset (Wire n C.size) :=
  P.image fun g => c (.gate g)

def Uniform (C : Circuit signature n 1) (S : Finset (Fin C.size))
    (c : Wire n C.size → Wire n C.size) : Prop :=
  ∀ g ∈ S, ∀ a, c ((C.program.lines g).wires a) = c (.gate g)

lemma paint (C : Circuit signature n 1) (P S : Finset (Fin C.size)) (hd : Disjoint P S) :
    ∃ c : Wire n C.size → Wire n C.size, Uniform C S c ∧
      P.card ≤ (colors (C := C) P c).card + S.card := by
  induction S using Finset.induction_on_max with
  | empty =>
    refine ⟨id, by simp [Uniform], ?_⟩
    have hh : Function.Injective (Wire.gate : Fin C.size → Wire n C.size) :=
      fun _ _ h => Wire.gate.inj h
    simp [colors, card_image_of_injective _ hh]
  | insert g S hmax ih =>
    obtain ⟨c, hu, he⟩ := ih (disjoint_of_subset_right (subset_insert _ _) hd)
    obtain ⟨θ, z, hθ, hcard⟩ := merge_inputs (colors (C := C) P c) (.gate g)
      (Unbranched.arity_le_two (C.program.lines g).op)
      (fun a => c ((C.program.lines g).wires a))
    let c' : Wire n C.size → Wire n C.size := fun w => if w = .gate g then z else θ (c w)
    have harg (l : Fin C.size) (hl : l ≤ g) (a : Fin (signature.Arity (C.program.lines l).op)) :
        c' ((C.program.lines l).wires a) = θ (c ((C.program.lines l).wires a)) := by
      have hne : (C.program.lines l).wires a ≠ .gate g := by
        intro h
        have hr := C.rank_lt_of_slotWire_eq (s := ⟨l,a⟩) h
        simp only [Wire.rank] at hr
        omega
      exact ite_eq_right hne
    refine ⟨c', ?_, ?_⟩
    · intro l hl a
      rcases mem_insert.mp hl with rfl | hl
      · rw [harg _ le_rfl, hθ]
        simp [c']
      · rw [harg _ (hmax _ hl).le, hu l hl]
        simp [c', (hmax _ hl).ne]
    have him : colors (C := C) P c' = (colors (C := C) P c).image θ := by
      rw [colors, colors, image_image]
      apply image_congr
      intro l hl
      have hne : l ≠ g := fun eq => disjoint_left.mp hd hl (eq.symm ▸ mem_insert_self _ _)
      simp [c', hne]
    rw [him, card_insert_of_notMem (fun h => (hmax _ h).false)]
    omega

end QGCT.Quantum.Components
