module

public import QGCT.Masking.Counting
public import QGCT.Masking.Witness
public import Cslib.Foundations.Data.Nat.PolynomialBound

/-!
# Padding bounded translated samples to any larger arity

The matching permutation acts on the original translation and leaves
all added translation bits fixed. The cardinality of a collection of
distinct predicates is unchanged, and the same circuit ignores the
extra input wires for free.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits
open Cslib.Circuits.Boolean (interpretation)

variable {n N m k : ℕ}

def pad (p : ℕ) (f : BooleanFunction n) : BooleanFunction (n+p) := f ∘ front n p

theorem pad_injective (n p : ℕ) : Function.Injective (pad (n := n) p) := by
  intro f g he
  funext x
  simpa [pad] using congrFun he (Fin.append x (fun _ => false))

theorem complexity_pad (p : ℕ) (f : BooleanFunction n) :
    complexity interpretation (single (pad p f)) ≤ complexity interpretation (single f) :=
  complexity_select f (Fin.castAdd p)

theorem SampleAgreement.pad {f g : BooleanFunction n} (h : SampleAgreement f g k) (p : ℕ) :
    SampleAgreement (pad p f) (pad p g) k := by
  intro ℓ hl xs
  obtain ⟨e,hi,he⟩ := h ℓ hl (front n p ∘ xs)
  let u (a : BitString (n+p)) := Fin.append (e (front n p a)) (back n p a)
  have hu : Function.Involutive u := by
    intro a
    simp only [u,front_append,back_append]
    rw [hi,append_front_back]
  refine ⟨hu.toPerm _, hu, fun a i => ?_⟩
  change f (shift (front n p a) (front n p (xs i))) =
    g (shift (front n p (u a)) (front n p (xs i)))
  rw [show front n p (u a) = e (front n p a) from front_append _ _]
  exact he (front n p a) i

/-- A single cubic budget for every choice of coefficient and word counts. -/
def easyBudget (N : ℕ) : ℕ := 1 + N * (N*N*5 + 5)

theorem easyBudget_poly : PolynomiallyBounded easyBudget := by
  refine polynomiallyBounded_iff_le.mpr ⟨11,3,fun N => ?_⟩
  unfold easyBudget
  linarith only [Nat.zero_le N,Nat.zero_le (N^2),Nat.zero_le (N^3)]

theorem evalCost_le_easyBudget (hfit : k*m+m ≤ N) : evalCost m k ≤ easyBudget N := by
  unfold evalCost stepCost easyBudget
  rw [← Nat.mul_assoc]
  have h1 : k*m ≤ N := by omega
  have h2 : m ≤ N := by omega
  gcongr

theorem many_padded_matches (hm : 0 < m) (hfit : k*m+m ≤ N) :
    ∃ g : BooleanFunction N, complexity interpretation (single g) ≤ easyBudget N ∧
      2 ^ (2 ^ m) ≤ {f : BooleanFunction N | SampleAgreement f g k}.ncard := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hfit
  obtain ⟨g,hg,hc⟩ := many_sample_matches hm k
  refine ⟨pad p g, (complexity_pad p g).trans (hg.trans (evalCost_le_easyBudget hfit)), ?_⟩
  rw [← Set.ncard_image_of_injective _ (pad_injective _ p)] at hc
  apply hc.trans
  apply Set.ncard_mono
  rintro _ ⟨f,hf,rfl⟩
  exact SampleAgreement.pad hf p

end QGCT.Masking
