module

public import QGCT.Walsh.Transfer
public import QGCT.Consistency.Panel

/-!
# Quantitative repair bound with a forbidden set of words at arbitrary lengths
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Walsh

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry (panel panel_truth panel_length panel_decode series_vars panel_read)
open QGCT.Swap (resources)
open Matrix
variable {d n p q t r : ℕ} {f : Word → Bool}

open QGCT.Deletion (Right)
open QGCT.Consistency (Band touched)
open QGCT.Consistency.Panel (suffix root)
variable {c b : Bool} {E : Finset Word}

def tail (p q : ℕ) (y : BitString d) := suffix p q (extend true y)
def cylinder (p q : ℕ) (y : BitString d) :=
  Band 3 (raw (d+1)) (4*(d+1)+2) (width d p q) (tail p q y)

theorem belongs (p q : ℕ) (b : Bool) (x y : BitString d) :
    cylinder p q y (test p q b x y) := root (extend b x) (extend true y) rfl

theorem distinct (d p q : ℕ) : QGCT.Consistency.Separated (@tail d p q) := by
  have h := QGCT.Consistency.Panel.separated (d+1) p q
  refine ⟨?_,fun _ _ => h.2 ..⟩
  intro x y he
  have ht : extend true x = extend true y := h.1 he
  exact funext fun i => congrFun ht i.succ

def touchedBy (E : Finset Word) (d p q : ℕ) :=
  touched E 3 (raw (d+1)) (4*(d+1)+2) (width d p q) (@tail d p q)

def correct (f : Word → Bool) (d p q : ℕ) (b : Bool) :=
  univ.filter fun y : BitString d => ∀ x, Right {u | f u = true} (test p q b x y)

def uncovered (f : Word → Bool) (E : Finset Word) (d p q : ℕ) (b : Bool) :=
  univ \ (correct f d p q b ∪ touchedBy E d p q)

theorem misses {y : BitString d} (hy : y ∈ uncovered f E d p q b) :
    (∃ x, ¬Right {u | f u = true} (test p q b x y)) ∧
      ∀ z, cylinder p q y z → z ∉ E := by
  have hn := (mem_sdiff.mp hy).2
  refine ⟨not_forall.mp fun h => hn (mem_union.mpr (.inl
    (mem_filter.mpr ⟨mem_univ _,h⟩))),fun z hz he => ?_⟩
  exact hn (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,z,he,hz⟩)))

theorem budget (f : Word → Bool) (E : Finset Word) (d p q : ℕ) (b : Bool) :
    2^d ≤ (correct f d p q b).card + E.card + (uncovered f E d p q b).card := by
  have he : (touchedBy E d p q).card ≤ E.card :=
    (distinct d p q).touched_le E _ _ _ _
  have hc := card_union_le (correct f d p q b) (touchedBy E d p q)
  have ht := card_sdiff_add_card_eq_card (subset_univ (correct f d p q b ∪ touchedBy E d p q))
  simp only [card_univ,BitString,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at ht
  unfold uncovered
  omega

theorem defects (f : Word → Bool) (E : Finset Word) (p q : ℕ) (b : Bool) (A : Board d) :
    ((2:ℝ)^d)^2 ≤
      (2:ℝ)^d * (A.rank + (E.card:ℝ) + (uncovered f E d p q b).card) +
        loss A (signs f d p q b) univ := by
  let S := correct f d p q b
  have he (y) (hy : y ∈ S) (x) : exactMatrix b x y = signs f d p q b x y := by
    have h := (mem_filter.mp hy).2 x
    have hh : f (test p q b x y) = (b ^^ (x ⬝ᵥ y)) :=
      Bool.eq_iff_iff.mpr (h.trans (value ..))
    simp only [signs,Matrix.of_apply,hh,exactMatrix,kernel]
  have hl := distance A b S
  rw [loss_eq A _ _ _ he] at hl
  have hu := hl.trans (add_le_add_right (loss_mono _ _ (subset_univ _)) _)
  have hc : (2:ℝ)^d ≤ S.card + (E.card:ℝ) + (uncovered f E d p q b).card := by
    exact_mod_cast budget f E d p q b
  nlinarith only [hu,mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ 2^d)]
end QGCT.Walsh
