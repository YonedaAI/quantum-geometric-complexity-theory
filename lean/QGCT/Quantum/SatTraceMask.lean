module

public import QGCT.Quantum.SatTraceRank

/-!
# Rank of row-dependent feature tests on accepted trace inputs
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

/-- The available square-free monomials of degree at most m. -/
def small (A : Type) [Fintype A] (m : ℕ) : Finset (Finset A) :=
  univ.filter fun P => P.card ≤ m

@[simp] lemma mem_small (P : Finset A) : P ∈ small A m ↔ P.card ≤ m := by
  simp [small]

def matchBits (a b : A → Bool) (P : Finset A) := ∀ i ∈ P, a i = b i

def bit (K : Type) [Field K] (b : Bool) : K := if b then 1 else 0

def slope (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

def equalBit (K : Type) [Field K] (b c : Bool) : K :=
  slope K b * bit K c + bit K (!b)

lemma equalBit_eq (b c : Bool) : equalBit K b c = if b = c then 1 else 0 := by
  cases b <;> cases c <;> simp [equalBit,bit,slope]

def matching (K : Type) [Field K] (a b : A → Bool) (P : Finset A) : K :=
  ∏ i ∈ P, equalBit K (a i) (b i)

omit [Fintype A] in
lemma matching_ne_zero (a b : A → Bool) (P : Finset A) :
    matching K a b P ≠ 0 ↔ matchBits a b P := by
  simp [matching,prod_ne_zero_iff,equalBit_eq,matchBits]

def coef (K : Type) [Field K] (a : A → Bool) (P U : Finset A) : K :=
  if U ⊆ P then (∏ i ∈ U, slope K (a i)) * ∏ i ∈ P \ U, bit K (!(a i)) else 0

def monomial (K : Type) [Field K] (b : A → Bool) (U : Finset A) : K :=
  ∏ i ∈ U, bit K (b i)

lemma matching_eq (a b : A → Bool) (P : Finset A) (hp : P.card ≤ m) :
    matching K a b P = ∑ U ∈ small A m, coef K a P U * monomial K b U := by
  rw [matching]
  unfold equalBit
  rw [prod_add]
  have eh : P.powerset ⊆ small A m := by
    intro U hu
    exact (mem_small _).mpr ((card_le_card (mem_powerset.mp hu)).trans hp)
  refine (sum_congr rfl (g:=fun U => coef K a P U * monomial K b U) ?_).trans (sum_subset eh ?_)
  · intro U hu
    rw [coef,ite_eq_left (mem_powerset.mp hu),monomial,prod_mul_distrib]
    ring
  intro U _ hu
  rw [coef,ite_eq_right (mt mem_powerset.mpr hu),zero_mul]

/-- Adaptive positions and their values can vary with the row. -/
def mask (K : Type) [Field K] (f : BitString n → A → Bool)
    (P : BitString n → Finset A) : Table n K :=
  Matrix.of fun x y => matching K (f x) (f y) (P x)

/-- Matching the m adaptively chosen features in each row costs at most one
rank unit per square-free monomial, without a factor for all sign patterns. -/
theorem mask_rank (K : Type) [Field K] (f : BitString n → A → Bool)
    (P : BitString n → Finset A) (hp : ∀ x, (P x).card ≤ m) :
    (mask K f P).rank ≤ (small A m).card := by
  let L : Matrix (BitString n) (↥(small A m)) K :=
    Matrix.of fun x U => coef K (f x) (P x) U
  let R : Matrix (↥(small A m)) (BitString n) K :=
    Matrix.of fun U y => monomial K (f y) U
  have he : mask K f P = L * R := by
    ext x y
    rw [mask, Matrix.of_apply,matching_eq (m:=m) _ _ _ (hp x),Matrix.mul_apply]
    exact (sum_attach (small A m) (fun U => coef K (f x) (P x) U * monomial K (f y) U)).symm
  rw [he,← Fintype.card_coe]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

end QGCT.Quantum.SatTrace
