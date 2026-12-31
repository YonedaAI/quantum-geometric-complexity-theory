module

public import QGCT.Cycles.Profiles

/-!
# Exact and fallback routes for comparing two tables
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Profiles

open Marking
variable {I K : Type*}

variable {L : List I} {D : Tables α I}

theorem idle {W : Type*} (a : W → Track I) (H : W → Prop) (N : Network α (Track I)) :
    Carries S N H a a := by
  refine ⟨1,?_,fun _ _ => rfl⟩
  induction N with
  | nil => rfl
  | cons g N ih => exact ⟨1,fun _ => rfl,ih⟩

def marked (L : List I) (i : I) := if i∈L then stop i else start i

theorem marked_injective (L : List I) : Function.Injective (marked L) := by
  intro i j h
  unfold marked at h
  split_ifs at h <;> simp [start,stop] at h <;> exact h

def pause (L : List I) (j i : I) : Track I := if i=j then none else marked L i

theorem pause_injective (L : List I) (j : I) : Function.Injective (pause L j) := by
  intro i k h
  unfold pause at h
  split_ifs at h
  · exact by subst_vars; rfl
  · simp only [marked,start,stop] at h
    split at h <;> contradiction
  · simp only [marked,start,stop] at h
    split at h <;> contradiction
  exact marked_injective _ h

theorem bypass_route [Fintype I] (hl : L.Nodup) (S : Set α) :
    Carries S (bypass L) (fun _ => True) start (marked L) := by
  induction L using List.reverseRecOn with
  | nil => simpa [bypass,show marked ([] : List I)=start by ext i; simp [marked]] using
      (Carries.refl (S:=S) (H:=fun _ => True) (start (I:=I)))
  | append_singleton L j ih =>
    have hn := List.nodup_append.mp hl
    have hj : j∉L := fun h => hn.2.2 j h j (by simp) rfl
    have ha : Carries S [touch j false] (fun _ => True) (marked L) (pause L j) := by
      apply Carries.single (marked_injective _) (pause_injective _ _)
      intro i _
      by_cases he : i=j
      · subst i
        simp [Stage.tag,touch,pause,marked,port,hj,start]
      simp [pause,he]
    have hb : Carries S [touch j true] (fun _ => True) (pause L j) (marked (L++[j])) := by
      apply Carries.single (pause_injective _ _) (marked_injective _)
      intro i _
      by_cases he : i=j
      · subst i
        simp [Stage.tag,touch,pause,marked,port,stop]
      simp [pause,he,marked]
    rw [bypass,List.flatMap_append]
    exact (ih hn.1).append (ha.append hb)

theorem fallback_route [Fintype I] [Nonempty I] (D : Tables α I) (S : Set α)
    (hl : L.Nodup) (hc : ∀ i, i∈L) :
    ∃ v : Equiv.Perm (Track I), Flow S (stages D L) 1 v ∧ ∀ i, v (start i)=stop i := by
  have hb := bypass_route hl S
  rw [show marked L=stop by funext i; simp [marked,hc]] at hb
  obtain ⟨v,hv,he⟩ := ((idle start (fun _ => True) [compare D,freely]).append hb).append
    (idle stop _ [merge])
  exact ⟨v,hv,fun i => he i trivial⟩

def frame (π : Equiv.Perm I) : Option I → Track I
  | none => none
  | some i => mid (π i)

theorem frame_injective (π : Equiv.Perm I) : Function.Injective (frame π) := by
  rintro (_|i) (_|j) he <;> simp [frame,mid] at he ⊢
  exact he

theorem entry_injective : Function.Injective (entry (I:=I)) := by
  rintro (_|i) (_|j) he <;> simp [entry,start] at he ⊢
  exact he

theorem exit_injective : Function.Injective (exit (I:=I)) := by
  rintro (_|i) (_|j) he <;> simp [exit,stop] at he ⊢
  exact he

theorem exact_route [Fintype I] [Nonempty I] (h : Balanced D S) (L : List I) :
    Carries S (stages D L) (fun _ => True) entry exit := by
  obtain ⟨π,hπ⟩ := h
  have ha : Carries S [compare D] (fun _ => True) entry (frame π) := by
    apply Carries.single entry_injective (frame_injective π)
    rintro (_|i) _
    · rfl
    exact (compare_iff _ _ _).mpr (hπ i)
  have hb : Carries S [freely] (fun _ => True) (frame π) (frame 1) := by
    apply Carries.single (frame_injective π) (frame_injective 1)
    rintro (_|i) _ <;> rfl
  have hc : Carries S [merge] (fun _ => True) (frame (I:=I) 1) exit := by
    apply Carries.single (frame_injective 1) exit_injective
    rintro (_|i) _ <;> rfl
  exact ((ha.append hb).append (idle _ _ (bypass L))).append hc

end Profiles

end Switching

end QGCT.Cycles
