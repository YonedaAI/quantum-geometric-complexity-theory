module

public import QGCT.First.Start

/-!
# A finite view of tapes missing one of the operations needed for reuse
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transit

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First
variable {Q : Type} {x y z : List ℕ} {p L T t : ℕ} {q : Q}
variable {d : Desc} {c : SCfg} {r : Entry}

abbrev Edit := Option (Option ℕ) × SignType

inductive Forbidden where
  | mark | left | right
  deriving DecidableEq, Fintype

def marks (e : Edit) := ∃ v, e.1 = some (some v)

def bans : Forbidden → Edit → Prop
  | .mark, e => ¬marks e
  | .left, e => e.2 ≠ .neg
  | .right, e => e.2 ≠ .pos

def prevents (d : Desc) (u : Forbidden) :=
  ∀ r ∈ d.table, ∀ e ∈ r.2.workTapes, bans u e

def limited (d : Desc) := d.tapes = 0 ∨ ∃ u, prevents d u

def clean (xs : List (Option ℕ)) := ∀ a ∈ xs, a = none

def safe : Forbidden → Tape → Prop
  | .mark,t => clean t.left ∧ clean t.right
  | .left,t => t.right.tail = []
  | .right,t => t.left = []

def inspect (x : Option ℕ) (a : Edit) : Option ℕ :=
  if a.2 = 0 then a.1.getD x else none

variable {u : Forbidden} {a : Edit} {v : Tape}

theorem clean.head {xs : List (Option ℕ)} (h : clean xs) : xs.headD none = none := by
  cases xs with
  | nil => rfl
  | cons x xs => exact h _ List.mem_cons_self

theorem clean.tail {xs : List (Option ℕ)} (h : clean xs) : clean xs.tail :=
  fun _ ha => h _ (List.mem_of_mem_tail ha)

theorem clean.cons {xs : List (Option ℕ)} {a : Option ℕ} (h : clean xs) (ha : a = none) :
    clean (a::xs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hh
  · exact ha
  exact h _ hh

theorem clean.stable (h : safe .mark v) (ha : bans .mark a) :
    safe .mark (a.1.elim v v.write) := by
  cases he : a.1 with
  | none => exact h
  | some e =>
    have hb : e = none := by
      cases e with
      | none => rfl
      | some x => exact False.elim (ha ⟨x,he⟩)
    exact ⟨h.1,h.2.tail.cons hb⟩

theorem written (h : safe u v) (ha : bans u a) : safe u (a.1.elim v v.write) := by
  cases u with
  | mark => exact clean.stable h ha
  | left => cases a.1 <;> exact h
  | right => cases a.1 <;> exact h

theorem moved (h : safe u v) (ha : bans u a) :
    safe u (v.move a.2) ∧ (v.move a.2).read = if a.2 = 0 then v.read else none := by
  cases hs : a.2 with
  | zero => exact ⟨h,rfl⟩
  | one =>
    cases u with
    | right => exact False.elim (ha hs)
    | left =>
      change v.right.tail = [] at h
      simp [safe,Tape.move,Tape.read,h]
    | mark =>
      change clean v.left ∧ clean v.right at h
      exact ⟨⟨h.1.cons h.2.head,h.2.tail⟩,h.2.tail.head⟩
  | neg_one =>
    cases u with
    | left => exact False.elim (ha hs)
    | right =>
      change v.left = [] at h
      simp [safe,Tape.move,Tape.read,h]
    | mark =>
      change clean v.left ∧ clean v.right at h
      exact ⟨⟨h.1.tail,h.2.cons h.1.head⟩,h.1.head⟩

theorem applied (h : safe u v) (ha : bans u a) :
    safe u (v.apply a) ∧ (v.apply a).read = inspect v.read a := by
  obtain ⟨hs,he⟩ := moved (written h ha) ha
  refine ⟨hs,?_⟩
  rw [Tape.apply,he,inspect]
  cases a.1 <;> rfl
end QGCT.Transit
