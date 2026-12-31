module

public import QGCT.Chain.Witness

/-!
# Probability weights with optimal strict gaps on the selected rows
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Chain

open Matrix
variable {I J : Type*} [LinearOrder I] [Fintype J]
variable {U A : Matrix I J ℝ} {w : J → ℝ} {ε : ℝ}

variable {s : Finset I}

theorem charges (hn : s.Nonempty) (hd : (2*(s.card:ℝ)-1)*ε < 1) :
    ∃ p : s → ℝ, (∑ i, p i) = 1 ∧ (∀ i, ε < p i) ∧
      ∀ i j : s, i < j → 2*ε < p j := by
  let b : s := ⟨s.min' hn,min'_mem _ _⟩
  let D := 2*(s.card:ℝ)-1
  have hs : (1:ℝ) ≤ s.card := by exact_mod_cast (show 1 ≤ s.card from card_pos.mpr hn)
  have hp : 0 < D := by unfold D; linarith
  have h : ε*D < 1 := by rwa [mul_comm]
  let p (i : s) := (2 - if i = b then 1 else 0) / D
  refine ⟨p,?_,?_,?_⟩
  · unfold p
    rw [←Finset.sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    simp only [Finset.sum_ite_eq',mem_univ,ite_true]
    apply (div_eq_iff hp.ne').mpr
    unfold D
    ring
  · intro i
    unfold p
    rw [lt_div_iff₀ hp]
    split <;> linarith
  intro i j hij
  have hj : j ≠ b := ne_of_gt (lt_of_le_of_lt (show b ≤ i from min'_le _ _ i.property) hij)
  unfold p
  rw [ite_eq_right hj,lt_div_iff₀ hp]
  linarith

theorem design (h : Nested U) (hp : Pack (fun _ => 1) 0 U s)
    (e : 0 ≤ ε) (hn : s.Nonempty) (hd : (2*(s.card:ℝ)-1)*ε < 1) :
    ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ Pack w ε U s := by
  choose f hf hg using fresh h hp
  obtain ⟨p,ht,hl,hu⟩ := charges hn hd
  have he (i : s) : 0 ≤ p i := e.trans (hl i).le
  refine ⟨push f p,push_nonneg f p he,push_one f p ht,?_,?_⟩
  · intro i hi
    let a : s := ⟨i,hi⟩
    rw [push_mass]
    calc
      ε < p a := hl a
      _ = p a * U a (f a) := by rw [hf,mul_one]
      _ ≤ _ := single_le_sum (f:=fun b => p b * U i (f b))
        (fun b _ => mul_nonneg (he b) (by rcases h.bits i (f b) with hh|hh <;> simp [hh]))
        (mem_univ a)
  intro i hi j hj hij
  let a : s := ⟨i,hi⟩
  let b : s := ⟨j,hj⟩
  have hh : 2*ε < p b := hu a b hij
  rw [push_mass,push_mass,←lt_sub_iff_add_lt',←sum_sub_distrib]
  refine lt_of_lt_of_le hh ?_
  have hb := single_le_sum (f:=fun t => p t * U j (f t) - p t * U i (f t))
    (fun t _ => sub_nonneg.mpr (mul_le_mul_of_nonneg_left (h.ordered hij.le _) (he t)))
    (mem_univ b)
  have h1 : U j (f b) = 1 := hf b
  rw [h1,hg b i hi hij,mul_one,mul_zero,sub_zero] at hb
  exact hb
end QGCT.Chain
