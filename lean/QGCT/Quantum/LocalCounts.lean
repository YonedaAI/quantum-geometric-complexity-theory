module

public import QGCT.Quantum.LocalTerm
public import Cslib.Foundations.Data.BitString
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Cslib.Computability.Circuit.Boolean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Leaf counts and local dependence of a circuit piece

Each input occurrence is charged separately, even when the same
variable appears on both sides of a gate. A gate-labelled leaf is
a value supplied by another piece.
-/

@[expose] public section

open Finset Cslib Cslib.Circuits

namespace QGCT.Quantum.Scope

variable {α β : Type*} {n g : ℕ}

namespace Term

theorem tally_mono (p : Term α) {u v : α → ℕ} (h : ∀ a, u a ≤ v a) :
    p.tally u ≤ p.tally v := by
  cases p with
  | const => exact le_rfl
  | live p =>
    change p.tally u ≤ p.tally v
    induction p with
    | lit a s => exact h a
    | node c l r hl hr => exact Nat.add_le_add hl hr

theorem tally_sum (p : Term α) (S : Finset β) (f : β → α → ℕ) :
    p.tally (fun a => ∑ i ∈ S, f i a) = ∑ i ∈ S, p.tally (f i) := by
  cases p with
  | const => simp [tally]
  | live p =>
    change p.tally _ = ∑ i ∈ S, p.tally (f i)
    induction p with
    | lit => rfl
    | node c l r hl hr => simp only [Tree.tally,hl,hr,sum_add_distrib]

theorem change [DecidableEq α] (p : Term α) {f h : α → Bool} (he : p.run f ≠ p.run h) :
    ∃ a, 0 < p.tally (fun b => if b = a then 1 else 0) ∧ f a ≠ h a := by
  cases p with
  | const => exact (he rfl).elim
  | live p =>
    change p.run f ≠ p.run h at he
    change ∃ a, 0 < p.tally _ ∧ _
    induction p with
    | lit a s =>
      refine ⟨a,by simp [Tree.tally],fun h' => he ?_⟩
      simp [Tree.run,h']
    | node c l r hl hr =>
      by_cases h' : l.run f = l.run h
      · obtain ⟨a,ha,hb⟩ := hr (fun hh => he (by simp [Tree.run,h',hh]))
        exact ⟨a,Nat.add_pos_right _ ha,hb⟩
      obtain ⟨a,ha,hb⟩ := hl h'
      exact ⟨a,Nat.add_pos_left ha _,hb⟩

theorem replace_zero (p : Term α) (z : α → Option Bool) (w : α → ℕ)
    (h : ∀ a, z a = none → w a = 0) : (p.replace z).tally w = 0 := by
  cases p with
  | const => rfl
  | live p =>
    change (p.replace z).tally w = 0
    induction p with
    | lit a s =>
      cases hz : z a with
      | none => exact (by simp [Tree.replace,hz,tally,Tree.tally,h _ hz])
      | some => simp [Tree.replace,hz,tally]
    | node c l r hl hr =>
      rw [Tree.replace]
      exact Nat.eq_zero_of_le_zero ((tally_join c _ _ w).trans (by simp [hl,hr]))

end Term

abbrev Piece (n g : ℕ) := Term (Wire n g)

def weight (S : Finset (Fin n)) : Wire n g → ℕ
  | .input i => if i ∈ S then 1 else 0
  | .gate _ => 0

def boundary : Wire n g → ℕ
  | .input _ => 0
  | .gate _ => 1

def pin (i : Fin n) (b : Bool) : Wire n g → Option Bool
  | .input j => if j = i then some b else none
  | .gate _ => none

def assign (S : Finset (Fin n)) (z : BitString n) : Wire n g → Option Bool
  | .input i => if i ∈ S then some (z i) else none
  | .gate _ => none

namespace Term

variable (p : Piece n g)

def hits (i : Fin n) : ℕ := p.tally (weight {i})

theorem tally_weight (S : Finset (Fin n)) :
    p.tally (weight S) = ∑ i ∈ S, p.hits i := by
  unfold hits
  rw [← tally_sum p S (fun i => weight {i})]
  congr 1
  funext w
  cases w <;> simp [weight]

theorem hit_pos (i : Fin n) :
    p.tally (fun b => if b = .input i then 1 else 0) = p.hits i := by
  unfold hits
  congr 1
  funext w
  cases w <;> simp [weight]

theorem hits_le {i : Fin n} {S : Finset (Fin n)} (hi : i ∈ S) :
    p.hits i ≤ p.tally (weight S) := by
  rw [tally_weight]
  exact single_le_sum (f:=p.hits) (fun _ _ => Nat.zero_le _) hi

theorem hits_assigned {i : Fin n} {S : Finset (Fin n)} (hi : i ∈ S) (z : BitString n) :
    (p.replace (assign S z)).hits i = 0 := by
  apply replace_zero
  intro w hw
  cases w with
  | gate => rfl
  | input j =>
    by_cases he : j = i
    · simp [assign,he,hi] at hw
    simp [weight,he]

theorem replace_insert {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) (z : BitString n)
    (b : Bool) :
    p.replace (assign (insert i S) (Function.update z i b)) =
      (p.replace (assign S z)).replace (pin i b) := by
  rw [replace_twice]
  congr 1
  funext w
  cases w with
  | gate => rfl
  | input j =>
    by_cases he : j = i <;> by_cases hs : j ∈ S <;>
      simp [assign,pin,he,hs,hi]

end Term

end QGCT.Quantum.Scope
