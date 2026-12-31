module

public import QGCT.Consistency.Product

/-!
# Testing exactly the first clause with at least two literals

The decoder may be noncanonical. At an internal node remove
one of the two initial literals of the first nonunit clause.
The two complete children and the parent keep the same pin
prefix, so they lie in the same disjoint class.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Fragment

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


def Unary (φ : CNF ℕ) := ∀ C ∈ φ, C.length ≤ 1

def Front (x y z : Word) := Cut x y ∧ Cut x z ∧
  ∃ (p q : CNF ℕ) (a b : Literal ℕ) (s : Clause ℕ), Unary p ∧
    formula x = p ++ (a :: b :: s) :: q ∧
    formula y = p ++ (b :: s) :: q ∧ formula z = p ++ (a :: s) :: q

theorem Front.split (h : Front x y z) : Deletion.Split x y z := by
  obtain ⟨ha,hb,p,q,a,b,s,_,hc⟩ := h
  exact ⟨ha,hb,p,q,a,b,s,hc⟩

theorem find {φ : CNF ℕ} (h : ¬ Unary φ) :
    ∃ (p q : CNF ℕ) (a b : Literal ℕ) (s : Clause ℕ), Unary p ∧ φ = p ++ (a :: b :: s) :: q := by
  induction φ with
  | nil => exact (h (by simp [Unary])).elim
  | cons C φ ih =>
    by_cases hc : C.length ≤ 1
    · have hn : ¬ Unary φ := by
        intro hu
        apply h
        intro D hd
        rcases List.mem_cons.mp hd with rfl|hd
        · exact hc
        exact hu D hd
      obtain ⟨p,q,a,b,s,hp,hh⟩ := ih hn
      refine ⟨C::p,q,a,b,s,?_,by rw [hh]; rfl⟩
      intro D hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact hc
      exact hp D hd
    match C with
    | [] | [_] => simp at hc
    | a::b::s => exact ⟨[],φ,a,b,s,by simp [Unary],rfl⟩

theorem front_exists (h : ¬ Thin x) : ∃ y z, Front x y z := by
  obtain ⟨p,q,a,b,s,hp,hx⟩ := find (φ := formula x) h
  obtain ⟨y,hy,h₁⟩ := erase_literal (s := []) (t := b::s) (l := a)
    (p := p) (q := q) hx (by simp)
  obtain ⟨z,hz,h₂⟩ := erase_literal (s := [a]) (t := s) (l := b)
    (p := p) (q := q) hx (by simp)
  exact ⟨y,z,hy,hz,p,q,a,b,s,hp,hx,h₁,h₂⟩

theorem unit_locks (tag : BitString r) : Unary (locks tag) := by
  intro C hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  simp [pin]

theorem front_lift (tag : BitString r) (h : Front x y z) :
    Front (Locks.code tag ++ x) (Locks.code tag ++ y) (Locks.code tag ++ z) := by
  obtain ⟨ha,hb,p,q,a,b,s,hp,hx,hy,hz⟩ := h
  refine ⟨ha.before _,hb.before _,locks tag ++ p,q,a,b,s,?_,?_,?_,?_⟩
  · intro C hc
    exact (List.mem_append.mp hc).elim (unit_locks tag C) (hp C)
  all_goals simp [Locks.code,Relay.read_prefix,hx,hy,hz]

theorem thin_lift (tag : BitString r) (h : Thin x) : Thin (Locks.code tag ++ x) := by
  intro C hc
  rw [Locks.code,Relay.read_prefix] at hc
  exact (List.mem_append.mp hc).elim (unit_locks tag C) (h C)

end QGCT.Consistency.Fragment
