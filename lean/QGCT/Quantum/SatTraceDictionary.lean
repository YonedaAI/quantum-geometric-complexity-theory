module

public import QGCT.Quantum.SatTraceProducts

/-!
# Simultaneous exponential rejection for all choices of wire tests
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

/-- Number of arbitrary Boolean wires whose values may be prescribed
simultaneously, selected after seeing the word. -/
def tests (m B : ℕ) := 48*m / (B.size+2)

lemma tests_card (m : ℕ) (A : Type) [Fintype A] :
    (small A (tests m (Fintype.card A))).card ≤ 2^(48*m) := by
  let L := (Fintype.card A).size
  let h := tests m (Fintype.card A)
  by_cases hz : tests m (Fintype.card A) = 0
  · rw [hz,small_zero]
    exact Nat.one_le_pow _ _ (by decide)
  have he : Fintype.card A ≤ 2^L * h :=
    (Nat.lt_size_self _).le.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz))
  calc
    _ ≤ _ := small_card _ (Nat.one_le_pow _ _ (by decide)) he
    _ ≤ (2^(L+2))^h := Nat.pow_le_pow_left (by rw [pow_add];omega) _
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)

variable {q : Program signature (288*m) k}

def exceptions (K : Type) [Field K] (f : BitString (288*m) → A → Bool) :=
  exceptional (products K f (tests m (Fintype.card A))) (2^(216*m))

theorem exceptions_card (K : Type) [Field K] (f : BitString (288*m) → A → Bool) :
    (exceptions K f).card ≤ 2^(264*m) := by
  refine (products_exception K f _ _).trans ?_
  refine (Nat.mul_le_mul_right _ (tests_card m A)).trans_eq ?_
  rw [← pow_add,show 48*m+216*m = 264*m by omega]

theorem exists_outside (K : Type) [Field K] (hm : 0 < m)
    (f : BitString (288*m) → A → Bool) : ∃ x, x ∉ exceptions K f := by
  by_contra! h
  have hs := exceptions_card K f
  rw [eq_univ_of_forall h,card_univ,words] at hs
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show 264*m < 288*m by omega)).not_ge hs

lemma differences (hm : 0 < m) (r : ℕ) (hr : 2^(216*m) < r + 2^(288*m-96*m)) :
    2^(215*m) < r := by
  have h₁ : 2^(288*m-96*m) ≤ 2^(215*m) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2^(215*m+1) ≤ 2^(216*m) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at h₂
  omega

theorem Good.many (hq : Good m q) (hm : 0 < m)
    {f : BitString (288*m) → A → Bool} {x : BitString (288*m)}
    (hx : x ∉ exceptions K f) {S : Block (288*m) k} (b : Balanced (96*m) S)
    {P : Finset A} (hp : P.card ≤ tests m (Fintype.card A)) :
    2^(215*m) < (witnesses q S x f P).card :=
  differences hm _ (joint hq.2 b hx hp)

theorem Good.observables (hq : Good m q) (hm : 0 < m)
    {f : BitString (288*m) → A → Bool} {x : BitString (288*m)}
    (hx : x ∉ exceptions K f) {S : Block (288*m) k} (b : Balanced (96*m) S)
    {g : BitString (288*m) → K} (hg : g ∈ products K f (tests m (Fintype.card A)))
    (he : g x ≠ 0) :
    2^(215*m) < ((nonzero g) \ crossing q S x).card :=
  differences hm _ (simultaneous hq.2 b hx hg he)

end QGCT.Quantum.SatTrace
