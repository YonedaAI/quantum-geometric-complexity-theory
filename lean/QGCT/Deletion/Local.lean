module

public import QGCT.Deletion.Literal

/-!
# A local consistency equation on the original binary SAT language
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

variable {x y z : Word}

theorem semantics (x : Word) :
    x ∈ sat.language ↔ ∃ τ, CNF.eval τ (formula x) = true := by
  rw [sat_language]
  rfl

theorem Split.correct (h : Split x y z) :
    x ∈ sat.language ↔ y ∈ sat.language ∨ z ∈ sat.language := by
  obtain ⟨_,_,p,q,a,b,s,hx,hy,hz⟩ := h
  rw [semantics,semantics,semantics,hx,hy,hz,←exists_or]
  apply exists_congr
  intro τ
  simp only [CNF.eval_append,CNF.eval_cons,Clause.eval_cons,
    Bool.and_eq_true,Bool.or_eq_true]
  tauto

def Thin (x : Word) := ∀ C ∈ formula x, C.length ≤ 1

theorem split_exists (h : ¬ Thin x) : ∃ y z, Split x y z := by
  unfold Thin at h
  push Not at h
  obtain ⟨C,hC,hl⟩ := h
  obtain ⟨p,q,hφ⟩ := List.mem_iff_append.mp hC
  match C with
  | [] | [_] => simp at hl
  | _::_::_ => exact split_at hφ

def requested (φ : CNF ℕ) (v : ℕ) : Bool :=
  φ.any fun C => C.any fun l => (l.1 == v) && l.2

def leaf (x : Word) := CNF.eval (requested (formula x)) (formula x)

theorem Thin.correct (h : Thin x) : x ∈ sat.language ↔ leaf x = true := by
  rw [semantics]
  refine ⟨?_,fun he => ⟨_,he⟩⟩
  rintro ⟨τ,hτ⟩
  have hl (C : Clause ℕ) (hc : C ∈ formula x) : ∃ l : Literal ℕ, C = [l] ∧ τ l.1 = l.2 := by
    have hh := List.all_eq_true.mp hτ C hc
    have hu := h C hc
    match C with
    | [] => exact False.elim (Bool.false_ne_true hh)
    | [l] => exact ⟨l,rfl,by simpa [Clause.eval,Literal.eval] using hh⟩
    | _::_::_ => simp at hu
  apply List.all_eq_true.mpr
  intro C hC
  obtain ⟨l,rfl,ht⟩ := hl C hC
  suffices hh : requested (formula x) l.1 = l.2 by simpa [Clause.eval,Literal.eval] using hh
  apply Bool.eq_iff_iff.mpr
  rw [requested,List.any_eq_true]
  constructor
  · rintro ⟨C,hc,hb⟩
    obtain ⟨a,rfl,ha⟩ := hl C hc
    simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.and_eq_true,beq_iff_eq] at hb
    rw [←ht,←hb.1,ha,hb.2]
  intro hb
  exact ⟨_,hC,by simp [hb]⟩

/-- All tests have one or three observations of the proposed answer function.
The clauses in a leaf have at most one literal, including possible empty clauses. -/
def Local (F : Set Word) (x : Word) :=
  (Thin x → (x ∈ F ↔ leaf x = true)) ∧
    ∀ y z, Split x y z → (x ∈ F ↔ y ∈ F ∨ z ∈ F)

theorem correct (x : Word) : Local sat.language x :=
  ⟨fun h => h.correct,fun _ _ h => h.correct⟩
end QGCT.Deletion
