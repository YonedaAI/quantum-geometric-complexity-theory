module

public import QGCT.Quantum.SatTraceSimultaneous

/-!
# All low-degree observables of an arbitrary Boolean dictionary
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {K : Type} [Field K] {A : Type} [Fintype A]
    {f : BitString n → A → Bool} {P : Finset A}

/-- An observable of degree at most m in a chosen Boolean dictionary is
a linear combination of square-free products of at most m features. -/
def products (K : Type) [Field K] (f : BitString n → A → Bool) (m : ℕ) :
    Submodule K (BitString n → K) :=
  Submodule.span K ((fun U y => monomial K (f y) U) '' (small A m : Set (Finset A)))

theorem products_dim (K : Type) [Field K] (f : BitString n → A → Bool) (m : ℕ) :
    Module.finrank K (products K f m) ≤ (small A m).card := by
  unfold products
  rw [← Finset.coe_image]
  refine (finrank_span_le_card (R:=K) _).trans ?_
  simpa using (card_image_le (f:=fun U y => monomial K (f y) U) (s:=small A m))

/-- Low-degree products include a row-adaptive test for arbitrary feature
values, including both positive and negative literals. -/
theorem match_mem (K : Type) [Field K] (a : A → Bool) (hp : P.card ≤ m) :
    (fun y => matching K a (f y) P) ∈ products K f m := by
  have he : (fun y => matching K a (f y) P) =
      ∑ U ∈ small A m, coef K a P U • (fun y => monomial K (f y) U) := by
    funext y
    simp only [matching_eq _ _ _ hp,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  apply Submodule.sum_mem
  intro U hu
  apply Submodule.smul_mem
  exact Submodule.subset_span (Set.mem_image_of_mem _ hu)

def witnesses (p : Program signature n k) (S : Block n k) (x : BitString n)
    (f : BitString n → A → Bool) (P : Finset A) :=
  univ.filter fun y => matchBits (f x) (f y) P ∧ ¬Accepts p (mix S (trace p y) (trace p x))

theorem joint (h : Overlap p) (b : Balanced d S) {q : ℕ}
    (hx : x ∉ exceptional (products K f m) q) (hp : P.card ≤ m) :
    q < (witnesses p S x f P).card + 2^(n-d) := by
  have he : witnesses p S x f P =
      nonzero (fun y => matching K (f x) (f y) P) \ crossing p S x := by
    ext
    simp [witnesses,nonzero,crossing,matching_ne_zero]
  rw [he]
  exact simultaneous h b hx (match_mem K _ hp)
    ((matching_ne_zero _ _ _).mpr fun _ _ => rfl)

theorem products_exception (K : Type) [Field K] (f : BitString n → A → Bool) (m q : ℕ) :
    (exceptional (products K f m) q).card ≤ (small A m).card * q :=
  (exceptional_bound _ _).trans (Nat.mul_le_mul_right _ (products_dim _ _ _))

end QGCT.Quantum.SatTrace
