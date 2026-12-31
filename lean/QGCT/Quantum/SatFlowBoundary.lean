module

public import QGCT.Quantum.SatFlowSlots

/-!
# The two Cauchy steps for a shared Boolean circuit
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

variable {R P : Finset (Pins C)} {v w : Pins C}

variable {K : Type} {θ : BitString n → K}

/-- Ordered neighboring inputs whose transcripts differ. -/
def boundary (θ : BitString n → K) (A : Finset (BitString n)) :=
  (hammingEdges A A).filter fun z => θ z.1 ≠ θ z.2

@[simp] lemma mem_boundary {z : BitString n × BitString n} :
    z ∈ boundary θ A ↔ z.1 ∈ A ∧ z.2 ∈ A ∧ hammingDist z.1 z.2 = 1 ∧ θ z.1 ≠ θ z.2 := by
  simp [boundary,and_assoc]

lemma boundary_split (θ : BitString n → K) (A B : Finset (BitString n)) :
    (boundary θ (A ∪ B)).card ≤
      (boundary θ A).card + (boundary θ B).card + 2*(hammingEdges A B).card := by
  have hs : boundary θ (A ∪ B) ⊆
      (boundary θ A ∪ boundary θ B) ∪ (hammingEdges A B ∪ hammingEdges B A) := by
    intro z hz
    simp only [mem_boundary,mem_union,mem_hammingEdges] at hz ⊢
    tauto
  have he := (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  rwa [card_hammingEdges_comm B A,← two_mul] at he

lemma sq_add {x y a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : x^2 ≤ a*s) (hy : y^2 ≤ b*t) :
    (x+y)^2 ≤ (a+b)*(s+t) := by
  have h : (2*x*y)^2 ≤ (a*t + b*s)^2 := by
    calc
      _ = 4 * (x^2*y^2) := by ring
      _ ≤ 4 * ((a*s)*(b*t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hx hy (sq_nonneg _) (by positivity)) (by norm_num)
      _ ≤ _ := by nlinarith only [sq_nonneg (a*t-b*s)]
  have h' : 2*x*y ≤ a*t + b*s := le_trans (le_abs_self _)
    ((sq_le_sq.mp h).trans_eq (abs_of_nonneg (by positivity)))
  nlinarith only [h',hx,hy]

def Law (θ : BitString n → K) (A : Finset (BitString n)) (l : ℕ) :=
  ((boundary θ A).card:ℝ)^2 ≤ l * A.card * info θ A

lemma law_split {l j : ℕ} (hd : Disjoint A B)
    (ht : ∀ x ∈ A, ∀ y ∈ B, θ x ≠ θ y)
    (ha : Law θ A l) (hb : Law θ B l)
    (he : (hammingEdges A B).card^2 ≤ j * A.card * B.card) :
    Law θ (A ∪ B) (l+j) := by
  have hu := sq_add (show 0 ≤ (l:ℝ)*A.card by positivity)
    (show 0 ≤ (l:ℝ)*B.card by positivity) (info_nonneg θ A) (info_nonneg θ B) ha hb
  rw [← mul_add,mul_assoc] at hu
  have hc : ((hammingEdges A B).card:ℝ)^2 ≤ (j:ℝ) * A.card * B.card := by exact_mod_cast he
  have hs := split_ge A.card B.card
  push_cast at hs
  have hk : (2*((hammingEdges A B).card:ℝ))^2 ≤
      j * (((A.card:ℝ)+B.card)*splitInfo A.card B.card) := by
    nlinarith only [hc,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) j)]
  have hw := sq_add (Nat.cast_nonneg (α:=ℝ) l) (Nat.cast_nonneg (α:=ℝ) j)
    (mul_nonneg (by positivity) (add_nonneg (info_nonneg θ A) (info_nonneg θ B)))
    (mul_nonneg (by positivity) (split_nonneg _ _)) hu hk
  rw [← mul_add,← mul_assoc] at hw
  have he' := Nat.cast_le (α:=ℝ) |>.mpr (boundary_split θ A B)
  unfold Law
  rw [info_split hd ht,card_union_of_disjoint hd]
  push_cast at he' ⊢
  exact (pow_le_pow_left₀ (by positivity) he' 2).trans hw

end QGCT.Quantum.SatFlow
