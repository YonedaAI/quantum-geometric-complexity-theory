module

public import QGCT.Catalog.SATWords

/-!
# An inner-product panel in the actual binary SAT language

One half of the word specifies the coefficients of a parity chain.
The other half fixes the data bits by unit clauses. The cumulative
parity variables are ordinary CNF variables with fixed-width binary
addresses.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Parity

open Matrix

def width (d : ℕ) := Nat.size (2*d+3)
def start (d : ℕ) := 2^(width d)
def parity (d i : ℕ) := start d + 2*i
def data (d i : ℕ) := start d + (2*i+1)

theorem gap (d : ℕ) : 2*d+3 < start d := Nat.size_le.mp le_rfl

def check (d i : ℕ) (v a b : Bool) : Clause ℕ :=
  [(parity d i,!a),(data d i,!b),(parity d (i+1),a ^^ (v && b))]

def link (d i : ℕ) (v : Bool) : CNF ℕ :=
  [check d i v false false, check d i v false true,
   check d i v true false, check d i v true true]

theorem eval_link (τ : ℕ → Bool) (d i : ℕ) (v : Bool) :
    CNF.eval τ (link d i v) = true ↔
      τ (parity d (i+1)) = (τ (parity d i) ^^ (v && τ (data d i))) := by
  simp only [link,check,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Literal.eval_mk]
  cases τ (parity d i) <;> cases τ (data d i) <;> cases τ (parity d (i+1)) <;>
    cases v <;> decide

def series (f : Fin d → CNF ℕ) : CNF ℕ := (List.ofFn f).flatten

theorem eval_series (τ : ℕ → Bool) (f : Fin d → CNF ℕ) :
    CNF.eval τ (series f) = true ↔ ∀ i, CNF.eval τ (f i) = true := by
  simp only [series,CNF.eval_eq_true_iff,List.mem_flatten,List.mem_ofFn]
  constructor
  · exact fun h i c hc => h _ ⟨f i,⟨i,rfl⟩,hc⟩
  rintro h c ⟨_,⟨i,rfl⟩,hc⟩
  exact h i c hc

def chain (x : BitString d) : CNF ℕ :=
  atom (parity d 0) false ++ series (fun i : Fin d => link d i.val (x i)) ++
    atom (parity d d) true

def entries (y : BitString d) : CNF ℕ :=
  series (fun i : Fin d => atom (data d i.val) (y i))

def partialParity (x y : BitString d) (n : ℕ) : Bool :=
  ∑ i : Fin n, if hi : i.val < d then x ⟨i.val,hi⟩ * y ⟨i.val,hi⟩ else false

@[simp] theorem init (x y : BitString d) : partialParity x y 0 = false := by
  simp [partialParity]
  rfl

theorem next (x y : BitString d) (i : Fin d) : partialParity x y (i.val+1) =
    (partialParity x y i.val ^^ (x i && y i)) := by
  unfold partialParity
  rw [Fin.sum_univ_castSucc,Bool.add_eq_xor]
  simp [Bool.mul_eq_and]

@[simp] theorem last (x y : BitString d) : partialParity x y d = x ⬝ᵥ y := by
  simp [partialParity,dotProduct]

theorem necessary (x y : BitString d) (τ : ℕ → Bool)
    (ha : CNF.eval τ (chain x) = true) (hb : CNF.eval τ (entries y) = true) :
    x ⬝ᵥ y = true := by
  simp only [chain,CNF.eval_append,Bool.and_eq_true_iff,eval_atom,eval_series,eval_link] at ha
  simp only [entries,eval_series,eval_atom] at hb
  have hh (i : ℕ) (hi : i ≤ d) : τ (parity d i) = partialParity x y i := by
    induction i with
    | zero => exact ha.1.1.trans (init x y).symm
    | succ i ih =>
      let j : Fin d := ⟨i,hi⟩
      rw [ha.1.2 j,hb j,show τ (parity d j.val) = partialParity x y j.val from ih (by omega)]
      exact (next _ _ _).symm
  exact (last x y).symm.trans ((hh d le_rfl).symm.trans ha.2)

end Parity

end QGCT.Catalog.Split
