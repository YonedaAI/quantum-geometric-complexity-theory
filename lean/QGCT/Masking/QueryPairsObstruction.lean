module

public import QGCT.Masking.QueryPairsSaturation

/-!
# A degree-n obstruction for two return cycles

Multiply the imbalances between accepted inputs on the two sides
of each coordinate. Every nonzero period kills at least one factor,
while a singleton table supported at the origin has value one.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Pairs

open Witness Fingerprint PlaceGram

variable {n q : ℕ}

def imbalance (i : Fin n) (f : BooleanFunction n) : ℂ :=
  ∑ x : BitString n, if f x then phaseSign (x i) else 0

def detector (f : BooleanFunction n) : ℂ := ∏ i, imbalance i f

def onePoint (n : ℕ) : BooleanFunction n := fun x => decide (x = origin n)

def pairTable (f : BooleanFunction n) (a b : BitString n) : BooleanFunction n :=
  fun x => translates f a x ^^ translates f b x

theorem linear (i : Fin n) : Expansion 1 (imbalance i) := by
  unfold imbalance
  apply Expansion.sum
  intro y
  apply Expansion.supported _ {y} (by simp)
  intro f g h
  rw [h _ (mem_singleton_self _)]

theorem aggregate (I : Finset (Fin n)) : Expansion (#I)
    (fun f : BooleanFunction n => ∏ i ∈ I, imbalance i f) := by
  induction I using Finset.induction_on with
  | empty => simp; exact Expansion.const _ _
  | insert i I hi ih =>
    simp only [card_insert_of_notMem hi,prod_insert hi]
    rw [add_comm]
    exact (linear i).mul ih

theorem degree_bound (hq : n ≤ q) : Expansion q (@detector n) := by
  have hh := aggregate (univ : Finset (Fin n))
  rw [card_univ,Fintype.card_fin] at hh
  have hl {u : BooleanFunction n → ℂ} (hu : Expansion n u) : Expansion q u := by
    induction hu with
    | add _ _ ih ih' => exact ih.add ih'
    | supported p S hs hp => exact .supported p S (hs.trans hq) hp
  exact hl hh

theorem detector_one (n : ℕ) : detector (onePoint n) = 1 := by
  apply prod_eq_one
  intro i _
  simp [imbalance,onePoint,phaseSign,origin]

theorem imbalance_zero (i : Fin n) (f : BooleanFunction n) (a : BitString n)
    (hi : a i = true) (hf : ∀ x, f (shift a x) = f x) : imbalance i f = 0 := by
  have he : imbalance i f = -imbalance i f := by
    unfold imbalance
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv (Rigidity.translate a)
    intro x
    rw [Rigidity.translate_apply,hf]
    cases hx : x i <;> cases hh : f x <;> norm_num [shift,hi,hx,phaseSign]
  linear_combination (norm := ring) he/2

theorem period_zero (f : BooleanFunction n) {a : BitString n}
    (ha : a ≠ origin n) (hf : ∀ x, f (shift a x) = f x) : detector f = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  exact prod_eq_zero (mem_univ i) (imbalance_zero i f a (Bool.eq_true_of_not_eq_false hi) hf)

theorem pair_zero (hn : 0 < n) (f : BooleanFunction n) (a b : BitString n) :
    detector (pairTable f a b) = 0 := by
  by_cases he : a = b
  · subst b
    exact prod_eq_zero (mem_univ (⟨0,hn⟩ : Fin n)) (by simp [imbalance,pairTable])
  apply period_zero _ (a := shift a b) (mt (Noise.shift_to_zero ..).mp he)
  intro x
  have ha : shift a (shift (shift a b) x) = shift b x := by rw [Noise.shift_assoc,shift_twice]
  have hb : shift b (shift (shift a b) x) = shift a x := by
    rw [Noise.shift_assoc,shift_comm a b,shift_twice]
  simp only [pairTable,translates,ha,hb,Bool.xor_comm]

theorem pair_column (f : BooleanFunction n) (a b : BitString n) (S : Finset (BitString n)) :
    character (pairTable f a b) S =
      character (translates f a) S * character (translates f b) S := by
  simp only [character,QGCT.Langlands.Arithmetic.walsh,pairTable,phaseSign_xor,prod_mul_distrib]

end Coherent.Pairs

end QGCT.Masking
