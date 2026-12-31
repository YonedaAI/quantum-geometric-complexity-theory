module

public import QGCT.Consistency.BenchmarkBits

/-!
# The bound holds between one fixed assignment and satisfiability

Any language accepting every all-false evaluation success and
rejecting every unsatisfiable instance pays the same gate lower
bound. In particular the lower bound holds for the evaluation
predicate of just the all-false assignment.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Benchmark

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}

open QGCT.Consistency.LocalBits

variable {F : Set Word} {tag : BitString r}


def zero (x : Word) : Bool := CNF.eval dark (formula x)

def accepts (F : Set Word) (x : Word) : Bool := decide (x ∈ F)

theorem accepts_iff (F : Set Word) (x : Word) : accepts F x = true ↔ x ∈ F := by
  simp [accepts]

theorem language_accepts (F : Set Word) : Master.language (accepts F) = F :=
  Set.ext (fun x => accepts_iff F x)

def Sandwich (F : Set Word) :=
  (∀ x, zero x = true → x ∈ F) ∧ ∀ x, x ∈ F → x ∈ Prefix.sat.language

theorem zero_sound : Sandwich (Master.language zero) :=
  ⟨fun _ hx => hx,fun _ hx => (semantics _).mpr ⟨dark,hx⟩⟩

theorem zero_correct (h : Clean x a) : zero x = a := by
  obtain ⟨φ,hx,he⟩ := h.1
  rw [zero,hx.read]
  exact he _ (fun _ _ => rfl)

theorem Sandwich.correct (h : Sandwich F) (hx : Clean x a) : accepts F x = a := by
  apply Bool.eq_iff_iff.mpr
  rw [accepts_iff]
  constructor
  · intro he
    obtain ⟨τ,hτ⟩ := (semantics _).mp (h.2 _ he)
    exact hx.2 τ hτ
  exact fun he => h.1 _ ((zero_correct hx).trans he)

def blank : BitString 0 := fun _ => false

theorem Sandwich.tracks (h : Sandwich F) (n : ℕ) : Tracks (accepts F) blank n := by
  intro x a _ hx
  exact h.correct hx

theorem Sandwich.charge (h : Sandwich F) (n : ℕ) :
    LocalBits.charge n 1 ≤ Centered.excess F n := by
  simpa [extent,language_accepts] using gates (h.tracks n)

theorem Sandwich.gates (h : Sandwich F) (n : ℕ) :
    2*n+n/37-72 ≤ complexity interpretation (Circuits.single (_root_.Language.slice F n)) := by
  apply le_trans _ ((h.charge n).trans_eq (Centered.excess_eq _ _))
  unfold LocalBits.charge
  omega

theorem zero_poly : ComputableInPolyTime zero encBits encBool := by
  let zeroRead (φ : Formula) := φ.all fun C => C.any fun l => !l.2
  have hv : ComputableInPolyTime zeroRead encCNF encBool := by unfold zeroRead; fun_prop
  have hf : ComputableInPolyTime formula encBits encCNF := by unfold formula; fun_prop
  have he : zero = zeroRead ∘ formula := by
    funext x
    unfold zero CNF.eval Clause.eval Literal.eval dark
    simp [zeroRead]
  rw [he]
  exact hv.comp hf

end QGCT.Consistency.Benchmark
