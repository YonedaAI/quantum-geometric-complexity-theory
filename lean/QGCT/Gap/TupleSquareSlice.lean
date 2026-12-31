module

public import QGCT.Gap.TupleSquareUpper

/-!
# Recognizing the two complementary labels condition

The initial address slice uses just the two constant bit
strings. Translation of addresses then determines every
label from one scalar predicate on the old inputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


variable {V : Table (n+k) k}


namespace Excess

variable {j L t : ℕ}


def Binary (V : Table (n+k) k) : Prop :=
  ∀ x : BitString n, V (fun _ => false) (Fin.append x (fun _ => false)) = true ∨
    V (fun _ => true) (Fin.append x (fun _ => false)) = true

def read (V : Table (n+k) k) (x : BitString n) :=
  V (fun _ => true) (Fin.append x (fun _ => false))

theorem binary (f : BooleanFunction n) (k : ℕ) : Binary (cell (k:=k) f) := by
  intro x
  simp only [accepts]
  cases f x with
  | false => exact Or.inl rfl
  | true => exact Or.inr rfl

theorem label (h : Binary V) (x : BitString n) :
    V (fun _ => read V x) (Fin.append x (fun _ => false)) = true := by
  cases he : read V x with
  | true => exact he
  | false => exact (h x).resolve_right (fun hh => by rw [show read V x = true from hh] at he; contradiction)

theorem action (h : Regular V) (h₀ : Binary V) (x : BitString n) (y : BitString k) :
    V (flip (read V x) y) (Fin.append x y) = true := by
  let w : BitString k := fun _ => read V x
  let a := flip (read V x) y
  have he : toggle (fun i => w i ^^ a i) n (Fin.append x (fun _ => false)) = Fin.append x y := by
    have hl :
        (Fin.append x (fun _ : Fin k => false)) ∘ Fin.castAdd k = x := funext (Fin.append_left _ _)
    rw [toggle,hl]
    congr 1
    funext i
    simp [Fin.append_right,w,a,flip]
    cases read V x <;> cases y i <;> decide
  have hh := congrFun (h.shift a w) (Fin.append x (fun _ => false))
  rw [Function.comp_apply,he] at hh
  exact hh.trans (label h₀ x)

theorem recover (h : Regular V) (h₀ : Binary V) : V = cell (read V) := by
  funext w z
  let x := z ∘ Fin.castAdd k
  let y := z ∘ Fin.natAdd n
  have he : Fin.append x y = z := by
    funext i
    cases i using Fin.addCases <;> simp [x,y]
  have ht : V (channel (read V) k z) z = true := by
    have hh := action h h₀ x y
    rw [he] at hh
    exact hh
  apply Bool.eq_iff_iff.mpr
  rw [cell,decide_eq_true_eq]
  exact ⟨fun hw => (h.total z).unique ht hw,fun hw => hw ▸ ht⟩

end Excess

end Cells

end QGCT.Gap.Tuple