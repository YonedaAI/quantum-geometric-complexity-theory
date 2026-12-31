module

public import QGCT.Deletion.Catalog

/-!
# Disjoint address classes closed under both children of every split
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

def name (b : Bool) : ℕ := if b then 1 else 0

def Named (b : ℕ) (C : Clause ℕ) := C ≠ [] ∧ ∀ l ∈ C, l.1 = b

def Mark : List ℕ → CNF ℕ → Prop
  | [],_ => True
  | _::_,[] => False
  | b::s,C::p => Named b C ∧ Mark s p

def region (s : List ℕ) : Set Word := {x | Mark s (formula x)}
def sector (s : Word) : Set Word := region (s.map name)

theorem mark_unique {s t : List ℕ} {p : CNF ℕ}
    (hs : Mark s p) (ht : Mark t p) (he : s.length = t.length) : s = t := by
  induction s generalizing t p with
  | nil => exact (List.length_eq_zero_iff.mp he.symm).symm
  | cons b s ih =>
    cases t with
    | nil => simp at he
    | cons a t =>
      cases p with
      | nil => exact False.elim hs
      | cons C p =>
        obtain ⟨⟨hn,hb⟩,hs⟩ := hs
        obtain ⟨⟨_,ha⟩,ht⟩ := ht
        obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil C hn
        have hh := (hb l hl).symm.trans (ha l hl)
        rw [hh,ih hs ht (by simpa using he)]

theorem sector_unique {s t : Word} {x : Word}
    (hs : x ∈ sector s) (ht : x ∈ sector t) (he : s.length = t.length) : s = t := by
  have hi : Function.Injective name := by intro b a;cases b <;> cases a <;> simp [name]
  have h' : s.map name = t.map name := mark_unique hs ht (by simp [he])
  exact List.map_injective_iff.mpr hi h'

theorem mark_length {s : List ℕ} {p : CNF ℕ} (hs : Mark s p) : s.length ≤ p.length := by
  induction s generalizing p with
  | nil => simp
  | cons b s ih =>
    cases p with
    | nil => exact False.elim hs
    | cons C p => exact Nat.succ_le_succ (ih hs.2)

theorem sector_length {x s : Word} (h : x ∈ sector s) : s.length ≤ x.length := by
  have hh : (s.map name).length ≤ (formula x).length := mark_length h
  rw [parse,List.length_map,List.length_map] at hh
  exact hh.trans (Prefix.parts _)

theorem mark_replace {C D : Clause ℕ} {p q : CNF ℕ} {s : List ℕ} (hs : Mark s (p ++ C :: q))
    (h : ∀ b, Named b C → Named b D) : Mark s (p ++ D :: q) := by
  induction p generalizing s with
  | nil =>
    cases s with
    | nil => exact trivial
    | cons b s => exact ⟨h b hs.1,hs.2⟩
  | cons E p ih =>
    cases s with
    | nil => exact trivial
    | cons b s => exact ⟨hs.1,ih hs.2⟩

theorem Split.region {x y z : Word} {s : List ℕ} (h : Split x y z) (hx : x ∈ region s) :
    y ∈ region s ∧ z ∈ region s := by
  obtain ⟨_,_,p,q,a,b,r,h1,h2,h3⟩ := h
  change Mark s (formula x) at hx
  rw [h1] at hx
  change Mark s (formula y) ∧ Mark s (formula z)
  rw [h2,h3]
  refine ⟨mark_replace hx (fun _ h => ⟨List.cons_ne_nil _ _,?_⟩),
    mark_replace hx (fun _ h => ⟨List.cons_ne_nil _ _,?_⟩)⟩
  · exact fun l hl => h.2 _ (List.mem_cons_of_mem _ hl)
  intro l hl
  apply h.2
  simp only [List.mem_cons] at *
  tauto

theorem Split.sector {x y z s : Word} (h : Split x y z) (hx : x ∈ sector s) :
    y ∈ sector s ∧ z ∈ sector s := h.region hx
end QGCT.Deletion
