module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Normalized pieces of a De Morgan circuit

A live piece is a tree with signed leaves and no constants. Combining
two pieces propagates every immediate constant. A controlling constant
makes the entire join constant, and its opposite removes just that
operand. Leaves carry arbitrary natural weights.
-/

@[expose] public section

open Finset

namespace QGCT.Quantum.Scope

inductive Tree (α : Type*) where
  | lit (a : α) (negative : Bool)
  | node (control : Bool) (left right : Tree α)

inductive Term (α : Type*) where
  | const (b : Bool)
  | live (p : Tree α)

variable {α : Type*}

def chooseBit (c a b : Bool) : Bool := if c then a || b else a && b

def signed (s b : Bool) : Bool := if s then !b else b

namespace Tree

def run (f : α → Bool) : Tree α → Bool
  | lit a s => signed s (f a)
  | node c l r => chooseBit c (l.run f) (r.run f)

def tally (w : α → ℕ) : Tree α → ℕ
  | lit a _ => w a
  | node _ l r => l.tally w + r.tally w

def flip : Tree α → Tree α
  | lit a s => lit a (!s)
  | node c l r => node (!c) l.flip r.flip

lemma run_flip (p : Tree α) (f : α → Bool) : p.flip.run f = !(p.run f) := by
  induction p with
  | lit a s => cases s <;> simp [flip,run,signed]
  | node c l r hl hr => cases c <;> simp [flip,run,chooseBit,hl,hr]

lemma tally_flip (p : Tree α) (w : α → ℕ) : p.flip.tally w = p.tally w := by
  induction p <;> simp_all [flip,tally]

end Tree

namespace Term

def atom (a : α) := live (Tree.lit a false)

def run (f : α → Bool) : Term α → Bool
  | const b => b
  | live p => p.run f

def tally (w : α → ℕ) : Term α → ℕ
  | const _ => 0
  | live p => p.tally w

def flip : Term α → Term α
  | const b => const (!b)
  | live p => live p.flip

def join (c : Bool) : Term α → Term α → Term α
  | const b, p => if b = c then const c else p
  | p, const b => if b = c then const c else p
  | live l, live r => live (.node c l r)

@[simp] lemma run_atom (a : α) (f : α → Bool) : (atom a).run f = f a := rfl
@[simp] lemma tally_atom (a : α) (w : α → ℕ) : (atom a).tally w = w a := rfl

@[simp] lemma run_flip (p : Term α) (f : α → Bool) : p.flip.run f = !(p.run f) := by
  cases p <;> simp [flip,run,Tree.run_flip]

@[simp] lemma tally_flip (p : Term α) (w : α → ℕ) : p.flip.tally w = p.tally w := by
  cases p <;> simp [flip,tally,Tree.tally_flip]

@[simp] lemma run_join (c : Bool) (p q : Term α) (f : α → Bool) :
    (join c p q).run f = chooseBit c (p.run f) (q.run f) := by
  rcases p with (_ | _) | p <;> rcases q with (_ | _) | q <;> cases c <;>
    simp [join,run,Tree.run,chooseBit]

lemma tally_join (c : Bool) (p q : Term α) (w : α → ℕ) :
    (join c p q).tally w ≤ p.tally w + q.tally w := by
  rcases p with (_ | _) | p <;> rcases q with (_ | _) | q <;> cases c <;>
    simp [join,tally,Tree.tally]

@[simp] lemma join_stop_left (c : Bool) (q : Term α) : join c (const c) q = const c := by
  simp [join]

@[simp] lemma join_stop_right (c : Bool) (p : Term α) : join c p (const c) = const c := by
  cases p <;> simp [join]

end Term

def Tree.replace (z : α → Option Bool) : Tree α → Term α
  | lit a s => match z a with
    | none => .live (.lit a s)
    | some b => .const (signed s b)
  | node c l r => Term.join c (l.replace z) (r.replace z)

namespace Term

def replace (z : α → Option Bool) : Term α → Term α
  | const b => const b
  | live p => p.replace z

variable (z : α → Option Bool)

lemma tally_replace (p : Term α) (w : α → ℕ) :
    (p.replace z).tally w ≤ p.tally w := by
  cases p with
  | const => simp [replace]
  | live p =>
    change (p.replace z).tally w ≤ p.tally w
    induction p with
    | lit a s => cases h : z a <;> simp [Tree.replace,h,tally,Tree.tally]
    | node c l r hl hr =>
      rw [Tree.replace,Tree.tally]
      exact (tally_join _ _ _ _).trans (Nat.add_le_add hl hr)

lemma replace_join (c : Bool) (p q : Term α) :
    (join c p q).replace z = join c (p.replace z) (q.replace z) := by
  cases p with
  | const b => by_cases h : b = c <;> simp [join,h,replace]
  | live l =>
    cases q with
    | const b =>
      rcases h : (Tree.replace z l) with (_ | _) | p <;> cases b <;> cases c <;>
        simp [join,h,replace]
    | live r => rfl

lemma replace_twice (y : α → Option Bool) (p : Term α) :
    (p.replace z).replace y = p.replace (fun a => (z a).or (y a)) := by
  cases p with
  | const => rfl
  | live p =>
    change (p.replace z).replace y = p.replace (fun a => (z a).or (y a))
    induction p with
    | lit a s => cases h : z a <;> simp [Tree.replace,h,replace]
    | node c l r hl hr => rw [Tree.replace,replace_join,hl,hr,Tree.replace]

lemma run_replace (f : α → Bool) (p : Term α) :
    (p.replace z).run f = p.run (fun a => (z a).getD (f a)) := by
  cases p with
  | const => rfl
  | live p =>
    change (p.replace z).run f = p.run (fun a => (z a).getD (f a))
    induction p with
    | lit a s => cases h : z a <;> simp [Tree.replace,h,run,Tree.run]
    | node c l r hl hr => rw [Tree.replace,run_join,hl,hr,Tree.run]

end Term

end QGCT.Quantum.Scope
