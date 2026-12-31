module

public import QGCT.Prefix.Approximation

/-!
# A common witness length for all words of bounded length
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

abbrev Input (m : ℕ) := Σ l : Fin (m+1), BitString l.val
def word (x : Input m) := List.ofFn x.2

theorem bounded (x : Input m) : (word m x).length ≤ m := by
  rw [word,List.length_ofFn]
  exact Nat.le_of_lt_succ x.1.isLt

theorem includes (x : List Bool) (h : x.length ≤ m) :
    ∃ z : Input m, word m z = x := by
  exact ⟨⟨⟨_,Nat.lt_succ_of_le h⟩,x.get⟩,List.ofFn_get x⟩

theorem monotone (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    intro x y h
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add (hf h) (hg h)
  | monomial j a =>
    intro x y h
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

abbrev ProofBits := BitString (D.length.eval m)

def truncate (x : Input m) (w : ProofBits D m) : D.Witness (word m x) :=
  w ∘ Fin.castLE (monotone D.length (bounded m x))

theorem onto (x : Input m) : Function.Surjective (truncate D m x) := by
  intro w
  let f := Fin.castLE (monotone D.length (bounded m x))
  have hi : Function.Injective f := by
    intro i j h
    have hi := congrArg Fin.val h
    exact Fin.ext hi
  exact ⟨Function.extend f w (fun _ => false),funext fun i => hi.extend_apply w (fun _ => false) i⟩

def verify (x : Input m) (w : ProofBits D m) := D.test (word m x) (truncate D m x w)

theorem verifies (x : Input m) :
    word m x ∈ D.language ↔ ∃ w, verify D m x w = true := by
  rw [D.mem_iff_count,Phase.count_pos]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨y,rfl⟩ := onto D m x w
    exact ⟨y,hw⟩
  rintro ⟨w,hw⟩
  exact ⟨_,hw⟩
end QGCT.Prefix
