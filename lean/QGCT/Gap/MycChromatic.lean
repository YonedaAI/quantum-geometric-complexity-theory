module

public import QGCT.Gap.ColorExponential

/-!
# The ordinary coloring threshold in Mycielski's construction

This is the classical one-color increment of Mycielski (1955),
doi:10.4064/cm-3-2-161-162. Removing a color containing the apex
requires reassigning its old vertices to the respective colors of
their shadows.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

namespace Myc

variable {V I : Type} {G : V → V → Prop} {a b N : ℕ}

theorem hit {v : V} {A : Multiset (Set V)} :
    1 ≤ mass (present v) A ↔ ∃ I ∈ A, v ∈ I := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons I A ih =>
    rw [← Multiset.singleton_add,mass_add,mass_single]
    by_cases h : v ∈ I
    · exact ⟨fun _ => ⟨I,by simp,h⟩,fun _ => by rw [show present v I = 1 by simp [present,h]]; omega⟩
    rw [show present v I = 0 by simp [present,h],zero_add,ih]
    exact ⟨fun ⟨J,hj,hv⟩ => ⟨J,Multiset.mem_add.mpr (Or.inr hj),hv⟩,
      fun ⟨J,hj,hv⟩ => ⟨J,(Multiset.mem_add.mp hj).resolve_left
        (fun he => h ((Multiset.mem_singleton.mp he) ▸ hv)),hv⟩⟩

def reassign (C J : Set (Next V)) := left J ∪ (right J ∩ left C)

theorem reassign_stable {C J : Set (Next V)} (hc : Stable (edge G) C) (hj : Stable (edge G) J) :
    Stable G (reassign C J) := by
  rintro u (hu | ⟨h₁,h₂⟩) v (hv | ⟨h₃,h₄⟩)
  · exact first_stable hj _ hu _ hv
  · exact hj (old u) hu (shadow v) h₃
  · exact hj (shadow u) h₁ (old v) hv
  exact first_stable hc _ h₂ _ h₄

theorem remove (h : Coloring (edge G) (N+1) 1) : Coloring G N 1 := by
  obtain ⟨A,ha,hv,hh⟩ := h
  obtain ⟨C,hc,h₀⟩ := hit.mp (hh none)
  have hs := hv _ hc
  obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem hc
  rw [Multiset.card_cons] at ha
  refine ⟨B.map (reassign C),by rw [Multiset.card_map]; omega,?_,?_⟩
  · intro J hj
    obtain ⟨K,hk,rfl⟩ := Multiset.mem_map.mp hj
    exact reassign_stable hs (hv _ (Multiset.mem_cons_of_mem hk))
  intro v
  apply hit.mpr
  by_cases he : old v ∈ C
  · obtain ⟨J,hj,hu⟩ := hit.mp (hh (shadow v))
    have ht : J ∈ B := (Multiset.mem_cons.mp hj).resolve_left (by
      rintro rfl
      exact hs none h₀ (shadow v) hu trivial)
    exact ⟨_,Multiset.mem_map.mpr ⟨J,ht,rfl⟩,Or.inr ⟨hu,he⟩⟩
  obtain ⟨J,hj,hu⟩ := hit.mp (hh (old v))
  have ht : J ∈ B := (Multiset.mem_cons.mp hj).resolve_left (by rintro rfl; exact he hu)
  exact ⟨_,Multiset.mem_map.mpr ⟨J,ht,rfl⟩,Or.inl hu⟩

theorem add (h : Coloring G N 1) : Coloring (edge G) (N+1) 1 := by
  obtain ⟨A,rfl,hv,hh⟩ := h
  refine ⟨A.map both + {{none}},by simp,valid_add.mpr ⟨?_,valid_single.mpr ?_⟩,?_⟩
  · intro J hj
    obtain ⟨I,hi,rfl⟩ := Multiset.mem_map.mp hj
    exact both_stable (hv _ hi)
  · simp [Stable,edge]
  intro x
  apply hit.mpr
  rcases x with _ | (v | v)
  · exact ⟨{none},by simp,by simp⟩
  all_goals
    obtain ⟨J,hj,hu⟩ := hit.mp (hh v)
    exact ⟨both J,Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨J,hj,rfl⟩)),hu⟩

theorem threshold (t : ℕ) : Coloring (stage t).G N 1 ↔ t+2 ≤ N := by
  induction t generalizing N with
  | zero =>
    change Coloring (fun a b : Bool => a ≠ b) N 1 ↔ _
    constructor
    · intro h
      have he := pairRatio.bound h
      omega
    intro hn
    refine ⟨{{false}} + (N-1) • {{true}},by simp; omega,?_,?_⟩
    · rw [valid_add]
      exact ⟨valid_single.mpr (by simp [Stable]),
        (valid_single.mpr (by simp [Stable])).scale _⟩
    intro v
    rw [mass_add,mass_smul,mass_single,mass_single]
    cases v <;> simp [present]
    omega
  | succ t ih =>
    change Coloring (edge (stage t).G) N 1 ↔ _
    cases N with
    | zero => exact ⟨fun h => by have := h.size; omega,by omega⟩
    | succ N =>
      exact ⟨fun h => by have := ih.mp (remove h); omega,fun h => add (ih.mpr (by omega))⟩

end Myc

end QGCT.Gap.Slices.Colors
