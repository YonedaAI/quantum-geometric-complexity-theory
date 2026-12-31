module

public import QGCT.Deletion.Blindness

/-!
# Check every empty clause immediately, including in nonunit formulas
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

variable {F : Set Word} {x : Word}

def EmptyClause (x : Word) := ([] : Clause ℕ) ∈ formula x

theorem EmptyClause.no (h : EmptyClause x) : x ∉ sat.language := by
  intro hh
  obtain ⟨τ,hτ⟩ := (semantics _).mp hh
  exact Bool.false_ne_true (List.all_eq_true.mp hτ [] h)

theorem empty_run (u w : Word) : EmptyClause (u ++ false :: false :: false :: w) := by
  obtain ⟨v,hv⟩ := restart u (false::w)
  rw [EmptyClause,parse,hv,List.map_append]
  apply List.mem_append_right
  rw [First.frames_cons,List.map_cons]
  have hh : clause (undelimit (false::w)) = [] := by simp [clause]
  rw [hh]
  exact List.mem_cons_self ..

theorem rarely_clear (n : ℕ) :
    density (fun x => ¬EmptyClause x) n ≤ (7/8:ℝ)^(n/3) := by
  have hw (x : Word) (h : ¬EmptyClause x) : Windows allowed3 x := by
    intro u z w he hz
    rw [he,hz,List.append_assoc] at h
    exact h (empty_run u w)
  convert pattern_density hw three n using 2
  norm_num

def Guarded (F : Set Word) (x : Word) :=
  if EmptyClause x then x ∈ F else Detects F x

theorem empty_right (h : EmptyClause x) : Guarded F x ↔ ¬Right F x := by
  simp [Guarded,h,Right,h.no]

theorem guarded_exact (F : Set Word) (m : ℕ) :
    (∀ x : Word, x.length ≤ m → Right F x) ↔
      ∀ x : Word, x.length ≤ m → ¬Guarded F x := by
  constructor
  · intro h x hx
    by_cases he : EmptyClause x
    · rw [empty_right he,not_not]
      exact h x hx
    rw [Guarded,ite_eq_right he]
    exact no_failure h hx
  intro h x hx
  by_contra hr
  obtain ⟨y,hy,hh,_,hd⟩ := propagate hr
  apply h y (hy.length_le.trans hx)
  by_cases he : EmptyClause y
  · exact (empty_right he).mpr hh
  rwa [Guarded,ite_eq_right he]
end QGCT.Deletion
