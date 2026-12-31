module

public import QGCT.Quantum.ShieldGraph

/-!
# Subdividing a row of a programmable directed graph

Work on a finite subset of the eventual vertices. Inserting a new
vertex immediately after a specified one moves the original outgoing
edges to the inserted vertex. Contraction proves the converse even
when the graph has many possible tours.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm QGCT.BooleanSemantics

namespace QGCT.Quantum.Bridge

abbrev Graph (m : ℕ) := Fin m → Fin m → Prop

variable {m : ℕ} {D : Finset (Fin m)} {a b p q u v w : Fin m} {G H : Graph m}

def Spans (D : Finset (Fin m)) (G : Graph m) :=
  ∃ ρ ∈ cyclesOn D, ∀ i ∈ D, G i (ρ i)

lemma Spans.mono (h : Spans D G) (he : ∀ i ∈ D, ∀ j ∈ D, G i j → H i j) : Spans D H := by
  obtain ⟨ρ,hρ,ht⟩ := h
  exact ⟨ρ,hρ,fun i hi => he i hi _ ((mem_cyclesOn.mp hρ).1.1.mapsTo hi) (ht i hi)⟩

lemma Spans.congr (he : ∀ i ∈ D, ∀ j ∈ D, G i j ↔ H i j) : Spans D G ↔ Spans D H :=
  ⟨fun h => h.mono fun i hi j hj => (he i hi j hj).mp,
   fun h => h.mono fun i hi j hj => (he i hi j hj).mpr⟩

def graft (D : Finset (Fin m)) (G : Graph m) (a u : Fin m) : Graph m :=
  fun i j => if i = a then j = u else (j ∈ D ∧ G (if i = u then a else i) j)

theorem inserted (ha : a ∈ D) (hu : u ∉ D) :
    Spans (insert u D) (graft D G a u) ↔ Spans D G := by
  have hau := ne_of_mem_of_not_mem ha hu
  constructor
  · rintro ⟨ρ,hρ,ht⟩
    have he : ρ a = u := by simpa [graft] using ht a (mem_insert_of_mem ha)
    have hs := contract_mem_cyclesOn hρ (mem_insert_of_mem ha) he
    rw [erase_insert hu] at hs
    refine ⟨_,hs,fun i hi => ?_⟩
    rw [Perm.mul_apply]
    by_cases h : i = a
    · subst i
      rw [swap_apply_left]
      exact (show _ ∧ G a (ρ u) by simpa [graft,hau.symm] using ht u (mem_insert_self _ _)).2
    have hiu := ne_of_mem_of_not_mem hi hu
    rw [swap_apply_of_ne_of_ne h hiu]
    exact (show _ ∧ G i (ρ i) by simpa [graft,h,hiu] using ht i (mem_insert_of_mem hi)).2
  rintro ⟨ρ,hρ,ht⟩
  have hs : ρ * swap a u ∈ cyclesOn (insert u D) :=
    extend_mem_cyclesOn (by simpa [hu] using hρ) (by simpa [hu] using ha) (mem_insert_self _ _)
  have hd (i) (hi : i ∈ D) : ρ i ∈ D := (mem_cyclesOn.mp hρ).1.1.mapsTo hi
  refine ⟨_,hs,fun i hi => ?_⟩
  rw [graft,Perm.mul_apply]
  rcases mem_insert.mp hi with rfl | hi
  · rw [ite_eq_right hau.symm,ite_eq_left rfl,swap_apply_right]
    exact ⟨hd _ ha,ht _ ha⟩
  have hiu := ne_of_mem_of_not_mem hi hu
  by_cases h : i = a
  · rw [ite_eq_left h,h,swap_apply_left,(mem_cyclesOn.mp hρ).2 _ hu]
  rw [ite_eq_right h,ite_eq_right hiu,swap_apply_of_ne_of_ne h hiu]
  exact ⟨hd _ hi,ht _ hi⟩

structure Triple (D : Finset (Fin m)) (u w v : Fin m) : Prop where
  first : u ∉ D
  middle : w ∉ D
  last : v ∉ D
  fstMid : u ≠ w
  fstLast : u ≠ v
  midLast : w ≠ v

def strand (D : Finset (Fin m)) (G : Graph m) (a u w v : Fin m) : Graph m :=
  fun i j => if i = a then j = u else if i = u then j = w else if i = w then j = v
    else j ∈ D ∧ G (if i = v then a else i) j

namespace Triple

variable (h : Triple D u w v)

lemma reverse (h : Triple D u w v) : Triple D v w u :=
  ⟨h.last,h.middle,h.first,h.midLast.symm,h.fstLast.symm,h.fstMid.symm⟩

include h in
theorem path (ha : a ∈ D) :
    Spans (insert v (insert w (insert u D))) (strand D G a u w v) ↔ Spans D G := by
  have hw : w ∉ insert u D := by simp [h.fstMid.symm,h.middle]
  have hv : v ∉ insert w (insert u D) := by simp [h.midLast.symm,h.fstLast.symm,h.last]
  rw [← inserted ha h.first,← inserted (mem_insert_self _ _) hw,
    ← inserted (mem_insert_self _ _) hv]
  apply Spans.congr
  intro i _ j _
  have hau := ne_of_mem_of_not_mem ha h.first
  have haw := ne_of_mem_of_not_mem ha h.middle
  have hav := ne_of_mem_of_not_mem ha h.last
  have hu := h.first
  have hw' := h.middle
  have hu₁ := h.fstMid
  have hu₂ := h.fstLast
  have hu₃ := h.midLast
  simp only [strand,graft,mem_insert]
  grind

end Triple

end QGCT.Quantum.Bridge
