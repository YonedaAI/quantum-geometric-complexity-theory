module

public import QGCT.Transit.Zippers
public import QGCT.Transit.Separation

/-!
# A finite state set even for unbounded symbols and head positions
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

abbrev Source := ℕ × List (Option ℕ)
def origin (r : Entry) : Source := (r.1.state,r.1.work)

def pool (d : Desc) := d.table.toFinset.image origin

/-- The outer option is absent exactly on a halted configuration.
The inner option is absent when no transition can read this source. -/
abbrev Signal (d : Desc) := Option (Option ↥(pool d))
abbrev Summary := Bool × Bool
abbrev State (d : Desc) := Signal d × Summary

def pack (d : Desc) (s : Option ℕ) (v : List (Option ℕ)) : Signal d :=
  s.map fun q => if h : (q,v) ∈ pool d then some ⟨(q,v),h⟩ else none

theorem absent {xs : List (Option ℕ)} (hv : (p,xs) ∉ pool d) (a : Option ℕ) :
    locate d ⟨p,a,xs⟩ = none := by
  by_contra hn
  obtain ⟨r,h⟩ := Option.ne_none_iff_exists'.mp hn
  obtain ⟨hm,hk⟩ := locate_spec h
  exact hv (mem_image.mpr ⟨r,List.mem_toFinset.mpr hm,by rw [origin,hk]⟩)

def flag (out : List ℕ) : Summary := (out.isEmpty,decide (out = [1]))

def record (o : Summary) : Option ℕ → Summary
  | none => o
  | some a => (false,o.1 && decide (a=1))

theorem record_eq (out : List ℕ) (a : Option ℕ) :
    flag (out ++ a.toList) = record (flag out) a := by
  cases a with
  | none => simp [record]
  | some a =>
    cases out with
    | nil => simp [flag,record]
    | cons x xs => simp [flag,record]

def code (d : Desc) (c : SCfg) (o : List ℕ) : State d :=
  (pack d c.state (c.workTapes.map Tape.read),flag o)

def react (d : Desc) (v : List (Option ℕ)) (o : Summary) (p : ℕ) (a : Option ℕ) :
    Option Entry → State d × ℕ
  | none => ((none,o),p)
  | some r =>
    ((pack d r.2.state (visible v r.2.workTapes),record o r.2.output),
      moveInput p a r.2.inputTape)

def update (d : Desc) (s : State d) (p : ℕ) (a : Option ℕ) : State d × ℕ :=
  match s.1 with
  | none | some none => ((none,s.2),p)
  | some (some k) => react d k.val.2 s.2 p a (locate d ⟨k.val.1,a,k.val.2⟩)

theorem value (d : Desc) (q : ℕ) (v : List (Option ℕ)) (o : Summary) (p : ℕ) (a : Option ℕ) :
    update d (pack d (some q) v,o) p a = react d v o p a (locate d ⟨q,a,v⟩) := by
  by_cases h : (q,v) ∈ pool d
  · simp [update,pack,h]
  simp [update,pack,h,absent h a,react]

theorem short_step (d : Desc) (s : State d) (p : ℕ) (a : Option ℕ) :
    (update d s p a).2 ≤ p+1 ∧ p ≤ (update d s p a).2+1 := by
  unfold update
  split <;> try simp
  unfold react
  split <;> simp
  rename_i r _
  cases r.2.inputTape <;> simp [moveInput] <;> first | omega | split <;> omega

def reader (d : Desc) : Reader (State d) where
  update := update d
  test s := s.1.isNone && s.2.2
  right s p a := (short_step d s p a).1
  left s p a := (short_step d s p a).2

theorem tests (d : Desc) (c : SCfg) (o : List ℕ) :
    (reader d).test (code d c o) = true ↔ (o,c.state.isNone) = ([1],true) := by
  cases hs : c.state <;> simp [reader,code,pack,flag,hs]
end QGCT.Transit
