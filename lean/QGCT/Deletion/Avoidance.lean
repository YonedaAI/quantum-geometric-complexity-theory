module

public import QGCT.Deletion.Propagation

/-!
# Counting possible parents when a bit pattern prevents a contradiction
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

abbrev Bits (n : ℕ) := Fin n → Bool

variable {k n : ℕ} (B : Bits k → Prop)

/-- All length-k windows belong to B, including those at unknown frame offsets. -/
def Windows (x : Word) :=
  ∀ (l : Word) (z : Bits k) (r : Word), x = l ++ List.ofFn z ++ r → B z

abbrev Within (n : ℕ) := {x : Bits n // Windows B (List.ofFn x)}

def density (P : Word → Prop) (n : ℕ) : ℝ :=
  (Fintype.card {x : Bits n // P (List.ofFn x)} : ℝ) / 2^n

theorem density_nonneg (P : Word → Prop) (n : ℕ) : 0 ≤ density P n := by
  unfold density
  positivity

theorem count_windows (n : ℕ) : Fintype.card (Within B (k+n)) ≤
    Fintype.card {z // B z} * Fintype.card (Within B n) := by
  let left (x : Bits (k+n)) : Bits k := fun j => x (Fin.castAdd n j)
  let right (x : Bits (k+n)) : Bits n := fun j => x (Fin.natAdd k j)
  have he (x : Bits (k+n)) :
      List.ofFn x = List.ofFn (left x) ++ List.ofFn (right x) := List.ofFn_add
  have hl (x : Within B (k+n)) : B (left x.val) :=
    x.property [] _ _ (he x.val)
  have hr (x : Within B (k+n)) : Windows B (List.ofFn (right x.val)) := by
    intro u z v hu
    apply x.property (List.ofFn (left x.val) ++ u) z v
    rw [he,hu]
    simp only [List.append_assoc]
  let g (x : Within B (k+n)) : {z // B z} × Within B n :=
    (⟨_,hl x⟩,⟨_,hr x⟩)
  have hi : Function.Injective g := by
    intro x y h
    have a : left x.val = left y.val := congrArg (fun z => z.1.val) h
    have b : right x.val = right y.val := congrArg (fun z => z.2.val) h
    apply Subtype.ext
    apply List.ofFn_injective
    rw [he,he,a,b]
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective _ hi

theorem iterate_windows (q r : ℕ) : Fintype.card (Within B (k*q+r)) ≤
    Fintype.card {z // B z} ^ q * 2^r := by
  induction q with
  | zero =>
    simp only [mul_zero,zero_add,pow_zero,one_mul]
    simpa [Bits] using Fintype.card_subtype_le (fun z : Bits r => Windows B (List.ofFn z))
  | succ q ih =>
    rw [Nat.mul_succ,add_comm (k*q),add_assoc,pow_succ',mul_assoc]
    exact (count_windows B _).trans (Nat.mul_le_mul_left _ ih)
end QGCT.Deletion
