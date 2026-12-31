module

public import QGCT.Transit.Tape

/-!
# Projection commutes with the simultaneous tape updates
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

def visible : List (Option ℕ) → List Edit → List (Option ℕ)
  | [], _ => []
  | l, [] => l
  | a::l, e::es => inspect a e :: visible l es

def sound (u : Forbidden) (ts : List Tape) := ∀ v ∈ ts, safe u v

variable {u : Forbidden} {ts : List Tape} {es : List Edit}

theorem show_all (h : sound u ts) (ha : ∀ a ∈ es, bans u a) :
    sound u (applyTapes ts es) ∧
      (applyTapes ts es).map Tape.read = visible (ts.map Tape.read) es := by
  induction ts generalizing es with
  | nil => exact ⟨h,rfl⟩
  | cons v ts ih =>
    cases es with
    | nil => exact ⟨h,rfl⟩
    | cons a es =>
      obtain ⟨hv,he⟩ := applied (h v List.mem_cons_self) (ha a List.mem_cons_self)
      obtain ⟨ht,hp⟩ := ih (fun t h' => h t (List.mem_cons_of_mem _ h'))
        (es:=es) (fun e h' => ha e (List.mem_cons_of_mem _ h'))
      refine ⟨?_,by simp only [applyTapes,List.map_cons,visible,he,hp]⟩
      intro t hh
      rcases List.mem_cons.mp hh with rfl|hb
      · exact hv
      exact ht _ hb

theorem count (ts : List Tape) (es : List Edit) :
    (applyTapes ts es).length = ts.length := by
  induction ts generalizing es with
  | nil => rfl
  | cons v ts ih => cases es <;> simp [applyTapes,ih]

def permitted (d : Desc) (u : Forbidden) := d.tapes = 0 ∨ prevents d u
def legal (d : Desc) (u : Forbidden) (ts : List Tape) :=
  ts.length = d.tapes ∧ sound u ts

theorem permitted_choice (hd : limited d) : ∃ u, permitted d u := by
  rcases hd with h|⟨u,h⟩
  · exact ⟨.mark,.inl h⟩
  exact ⟨u,.inr h⟩

theorem initial (d : Desc) (u : Forbidden) : legal d u (init d).workTapes := by
  refine ⟨by simp [init],fun v hv => ?_⟩
  rw [init] at hv
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hv
  cases u <;> simp [safe,clean]

theorem transition (hd : permitted d u) (ht : legal d u ts) (hr : r ∈ d.table) :
    legal d u (applyTapes ts r.2.workTapes) ∧
      (applyTapes ts r.2.workTapes).map Tape.read = visible (ts.map Tape.read) r.2.workTapes := by
  rcases hd with h|h
  · obtain rfl : ts = [] := List.length_eq_zero_iff.mp (ht.1.trans h)
    exact ⟨ht,rfl⟩
  obtain ⟨ha,hb⟩ := show_all ht.2 (h r hr)
  exact ⟨⟨(count ..).trans ht.1,ha⟩,hb⟩
end QGCT.Transit
