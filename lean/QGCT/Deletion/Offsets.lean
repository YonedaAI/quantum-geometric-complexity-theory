module

public import QGCT.Deletion.Propagation

/-!
# Two synchronization bits force a nonunit clause at any alignment
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

theorem skip (u w : Word) :
    ∃ v, frames (dropDelimited (u ++ false :: false :: w)) = v ++ frames w := by
  match u with
  | [] => exact ⟨[[]], First.frames_cons false w⟩
  | [true] => exact ⟨[],rfl⟩
  | true :: _ :: t => exact skip t w
  | false :: t =>
    obtain ⟨v,hv⟩ := skip t w
    change ∃ v, frames (t ++ false :: false :: w) = v ++ frames w
    rw [frames_of_ne_nil (by simp),hv]
    exact ⟨_ :: v,rfl⟩

theorem restart (u w : Word) :
    ∃ v, frames (u ++ false :: false :: w) = v ++ frames w := by
  obtain ⟨v,hv⟩ := skip u w
  rw [frames_of_ne_nil (by simp),hv]
  exact ⟨_ :: v,rfl⟩

theorem two_literals (a : Bool) (w : Word) :
    ¬ Thin (true :: false :: true :: a :: w) := by
  intro ht
  have h := ht (clause (false :: a :: undelimit w)) (by
    rw [parse, First.frames_cons,List.map_cons]
    exact List.mem_cons_self ..)
  simp only [clause, First.frames_cons, dropDelimited, List.length_map,List.length_cons] at h
  omega

theorem after_sync (u w : Word) (a : Bool) :
    ¬ Thin (u ++ false :: false :: true :: false :: true :: a :: w) := by
  intro ht
  apply two_literals a w
  intro c hc
  obtain ⟨v,hv⟩ := restart u (true :: false :: true :: a :: w)
  apply ht
  rw [parse,hv,List.map_append,←parse]
  exact List.mem_append_right _ hc
end QGCT.Deletion
