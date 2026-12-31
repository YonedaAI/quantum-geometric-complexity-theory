module

public import Cslib.Computability.Circuit.Boolean.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# A finite code for each Boolean program

At a gate with `m + k` available wires, a line is a constant, a wire to
negate, or a choice of binary operation and two ordered wires. The mixed-radix
code uses exactly the legal choices. It includes fan-out, repeated arguments
and unused gates. No semantic test enters the encoding.
-/

@[expose] public section

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

/-- The number of legal lines after `k` gates. -/
def letters (m k : ℕ) : ℕ :=
  2 + ((m + k) + 2 * ((m + k) * (m + k)))

/-- The number of syntactic programs with exactly the indicated gate count. -/
def count (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => count m k * letters m k

/-- A compact representation eliminating the dependent arity of `Line`. -/
def lineEquiv (m k : ℕ) :
    Line signature m k ≃ Bool ⊕ Wire m k ⊕ (Bool × Wire m k × Wire m k) where
  toFun
    | ⟨.const b, _⟩ => .inl b
    | ⟨.not, w⟩ => .inr (.inl (w 0))
    | ⟨.and, w⟩ => .inr (.inr (false, w 0, w 1))
    | ⟨.or, w⟩ => .inr (.inr (true, w 0, w 1))
  invFun
    | .inl b => ⟨.const b, Fin.elim0⟩
    | .inr (.inl a) => ⟨.not, fun _ => a⟩
    | .inr (.inr (false, a, b)) => ⟨.and, fun i => if i = 0 then a else b⟩
    | .inr (.inr (true, a, b)) => ⟨.or, fun i => if i = 0 then a else b⟩
  left_inv := by
    rintro ⟨o,w⟩
    cases o <;> refine Line.ext (by rfl) ?_ <;> funext i
    · exact Fin.elim0 i
    · change Fin 1 at i
      fin_cases i
      rfl
    all_goals
      change Fin 2 at i
      fin_cases i <;> rfl
  right_inv := by
    rintro (b|a|⟨(_|_),a,b⟩) <;> rfl

/-- Input wires precede gate wires at every slot. -/
def wireCode (m k : ℕ) : Wire m k ≃ Fin (m + k) :=
  (Wire.equiv m k).trans finSumFinEquiv

def lineCode (m k : ℕ) : Line signature m k ≃ Fin (letters m k) :=
  let w := wireCode m k
  let pair := (w.prodCongr w).trans finProdFinEquiv
  let binary := (finTwoEquiv.symm.prodCongr pair).trans finProdFinEquiv
  let nonconst := (w.sumCongr binary).trans finSumFinEquiv
  (lineEquiv m k).trans ((finTwoEquiv.symm.sumCongr nonconst).trans finSumFinEquiv)

/-- Each code decodes to a legal straight-line program, with both round trips. -/
def programCode (m : ℕ) : (k : ℕ) → Program signature m k ≃ Fin (count m k)
  | 0 => (Program.emptyEquiv signature m).trans (Equiv.ofUnique _ (Fin 1))
  | k + 1 => (Program.gateEquiv signature m k).trans
      (((programCode m k).prodCongr (lineCode m k)).trans finProdFinEquiv)

end QGCT.Catalog
