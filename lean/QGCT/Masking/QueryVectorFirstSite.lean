module

public import QGCT.Masking.QueryVectorContextOptimum

/-!
# Counting conflicts at the first active tensor site
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

variable [Fintype I]
    {A : Finset (BitString n)} {D : (I → BitString n) → Prop} [DecidablePred D]
    {r : ℕ}

def Earlier (A : Finset (BitString n)) (i : I) (z : R) :=
  ∀ j, Fintype.equivFin I j < Fintype.equivFin I i → z j ∉ A

def FirstHit (A : Finset (BitString n)) (i : I) (z : R) :=
  z i ∈ A ∧ Earlier A i z

theorem first_line (i : I) (u : R) (x : BitString n) :
    FirstHit A i (line i u x) ↔ x ∈ A ∧ Earlier A i u := by
  unfold FirstHit Earlier
  rw [line_at]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [line_off _ _ (fun he => (ne_of_lt hj) (congrArg _ he))]

theorem first_unique {i j : I} {z : R} (hi : FirstHit A i z) (hj : FirstHit A j z) :
    i = j := by
  apply (Fintype.equivFin I).injective
  exact le_antisymm (le_of_not_gt fun hl => hi.2 _ hl hj.1)
    (le_of_not_gt fun hl => hj.2 _ hl hi.1)

theorem first_exists (z : R) : (∃ i, FirstHit A i z) ↔ ¬ ∀ i, z i ∉ A := by
  constructor
  · rintro ⟨i,hi⟩ hz
    exact hz i hi.1
  intro hz
  push Not at hz
  have hn : (univ.filter fun i => z i ∈ A).Nonempty := by simpa [Finset.Nonempty] using hz
  obtain ⟨i,hi,hle⟩ := exists_min_image _ (Fintype.equivFin I) hn
  refine ⟨i,(mem_filter.mp hi).2,fun j hj h => ?_⟩
  exact (not_le_of_gt hj) (hle j (mem_filter.mpr ⟨mem_univ _,h⟩))

variable [DecidableEq I]

theorem line_sum (i : I) (D : R → Prop) [DecidablePred D] :
    ∑ u : R, #{x | D (line i u x)} = 2^n * #{z | D z} := by
  have he := Equiv.sum_comp (exchange (n:=n) i) (fun p => if D p.1 then (1:ℕ) else 0)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  change (∑ u : R, ∑ x, if D (line i u x) then 1 else 0) = _ at he
  conv_rhs at he => rw [sum_comm]
  simpa [← sum_filter] using he

theorem first_count (i : I) (h : ∀ u, r ≤ #{x ∈ A | D (line i u x)}) :
    r * #{z | FirstHit A i z} ≤ #A * #{z | FirstHit A i z ∧ D z} := by
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2^n by positivity)
  rw [mul_left_comm,mul_left_comm (2^n) #A,← line_sum i,← line_sum i,mul_sum,mul_sum]
  apply sum_le_sum
  intro u _
  by_cases hu : Earlier A i u
  · simp only [first_line,hu,and_true,filter_mem_eq_inter,univ_inter]
    rw [mul_comm]
    rw [← filter_filter,filter_mem_eq_inter,univ_inter]
    exact Nat.mul_le_mul_left #A (h u)
  simp [first_line,hu]


theorem first_sum (A : Finset (BitString n)) (D : R → Prop) [DecidablePred D] :
    (∑ i : I, #{z | FirstHit A i z ∧ D z}) =
      #{z : R | (¬ ∀ i, z i ∉ A) ∧ D z} := by
  let F := fun i : I => univ.filter fun z : R => FirstHit A i z ∧ D z
  have hd : (↑(univ : Finset I) : Set I).PairwiseDisjoint F := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun z hz hw => hij
      (first_unique (mem_filter.mp hz).2.1 (mem_filter.mp hw).2.1)
  rw [← card_biUnion hd]
  apply congrArg Finset.card
  ext z
  simp [F,← first_exists,exists_and_right]

theorem first_amplification
    (h : ∀ i u, r ≤ #{x ∈ A | D (line i u x)}) :
    r * ((2^n)^Fintype.card I - (2^n - #A)^Fintype.card I) ≤ #A * #{z | D z} := by
  have hh := sum_le_sum (s:=univ) (fun i _ => first_count i (h i))
  rw [← mul_sum,← mul_sum,first_sum] at hh
  have ha := first_sum (I:=I) A fun _ => True
  simp only [and_true] at ha
  rw [ha] at hh
  have he := card_filter_add_card_filter_not (s:=univ) (fun z : R => ∀ i, z i ∉ A)
  rw [all_equal (fun x => x ∉ A),card_univ,Fintype.card_fun,rows] at he
  have hv : #{x | x ∉ A} = 2^n - #A := by
    rw [show univ.filter (fun x => x ∉ A) = Aᶜ by ext;simp,card_compl,rows]
  rw [hv] at he
  rw [← he,Nat.add_sub_cancel_left]
  exact hh.trans (Nat.mul_le_mul_left _ (card_le_card
    (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.2⟩)))

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
