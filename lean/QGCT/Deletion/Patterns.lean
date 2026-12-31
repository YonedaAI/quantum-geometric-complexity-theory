module

public import QGCT.Deletion.Offsets
public import QGCT.Deletion.Density

/-!
# Explicit patterns excluding SAT inputs and detectable constant mistakes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

abbrev allowed3 (z : Bits 3) : Prop := List.ofFn z ≠ [false,false,false]

abbrev allowed6 (z : Bits 6) : Prop :=
  ∀ a : Bool, List.ofFn z ≠ [false,false,true,false,true,a]

theorem excludes3 (x : Word) (h : x ∈ sat.language) : Windows allowed3 x := by
  intro u z w he hz
  rw [he,hz,List.append_assoc] at h
  obtain ⟨v,hv⟩ := restart u (false::w)
  obtain ⟨τ,hτ⟩ := (semantics _).mp h
  have hc : [] ∈ formula (u ++ false :: false :: false :: w) := by
    rw [parse,hv,List.map_append]
    apply List.mem_append_right
    rw [First.frames_cons,List.map_cons]
    have hh : clause (undelimit (false::w)) = [] := by simp [clause]
    rw [hh]
    exact List.mem_cons_self ..
  exact Bool.false_ne_true (List.all_eq_true.mp hτ [] hc)

theorem excludes6 (x : Word) (h : Thin x) : Windows allowed6 x := by
  intro u z w he a hz
  rw [he,hz,List.append_assoc] at h
  exact after_sync u w a h

theorem three : Fintype.card {z // allowed3 z} = 7 := by decide +kernel

theorem six : Fintype.card {z // allowed6 z} = 62 := by decide +kernel

theorem constant_detects (x : Word) :
    Detects Set.univ x ↔ Thin x ∧ x ∉ sat.language := by
  rw [Detects]
  simp only [Set.mem_univ,true_iff,or_true,not_true_eq_false,and_false,
    exists_false,or_false]
  exact and_congr_right fun ht => not_congr ht.correct.symm
end QGCT.Deletion
