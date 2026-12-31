module

public import QGCT.Gap.TwistSelection

/-!
# A uniform additive error for three-incidence packing

The constraint charges cancel against each other. The result
depends only on the number of items, with no dependence on
the capacities or the number of constraints.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Priority

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {α β : Type} [DecidableEq α] [DecidableEq β]

variable {I : α → Finset β} {x : α → ℝ} {b : β → ℕ} {F S : Finset α}

def load (I : α → Finset β) (F : Finset α) (x : α → ℝ) (j : β) :=
  ∑ t ∈ F, if j ∈ I t then x t else 0

omit [DecidableEq α] in
theorem load_one (I : α → Finset β) (F : Finset α) (j : β) :
    load I F (fun _ => 1) j = used I F j := by
  simp [load,used]

variable {q : β → ℝ}

theorem Charge.item (h : Charge I x b F S q) (hp : ∀ t, 0 ≤ x t) (hu : ∀ t, x t ≤ 1)
    (hs : ∀ t, (I t).card = 3) (t : α) (ht : t ∈ F) :
    x t - loss ≤ (if t ∈ S then 1 else 0) +
      (x t * (∑ j ∈ I t, q j) - if t ∈ S then ∑ j ∈ I t, q j else 0) := by
  by_cases he : t ∈ S
  · have hq : (∑ j ∈ I t, q j) ≤ 3*score (x t) := by
      simpa only [sum_const,hs,nsmul_eq_mul,Nat.cast_ofNat] using sum_le_sum (h.upper t he)
    simpa [he,sub_mul] using selected (hp t) (hu t) hq
  obtain ⟨j,hj,hq⟩ := h.lower t ht he
  simpa [he] using unselected (hp t)
    (hq.trans (single_le_sum (f:=q) (fun i _ => h.pos i) hj))

variable [Fintype β]

omit [DecidableEq α] in
theorem swap (I : α → Finset β) (F : Finset α) (x : α → ℝ) (q : β → ℝ) :
    (∑ t ∈ F, x t * ∑ j ∈ I t, q j) = ∑ j, load I F x j * q j := by
  simp only [load,sum_mul]
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun t _ => ?_
  simp only [ite_mul,zero_mul,sum_ite_mem,univ_inter,mul_sum]

omit [DecidableEq α] in
theorem Charge.total (h : Charge I x b F S q) (hx : ∀ j, load I F x j ≤ b j) :
    (∑ t ∈ F, x t * ∑ j ∈ I t, q j) ≤ ∑ t ∈ S, ∑ j ∈ I t, q j := by
  have he := swap I S (fun _ => 1) q
  simp only [one_mul,load_one] at he
  rw [swap,he]
  refine sum_le_sum fun j _ => ?_
  rcases h.active j with h₀|hb
  · simp [h₀]
  rw [hb]
  exact mul_le_mul_of_nonneg_right (hx j) (h.pos j)

theorem Selection.bound (h : Selection I x b F S) (hp : ∀ t, 0 ≤ x t)
    (hu : ∀ t, x t ≤ 1) (hs : ∀ t, (I t).card = 3) (hx : ∀ j, load I F x j ≤ b j) :
    (∑ t ∈ F, x t) ≤ S.card + F.card*loss := by
  obtain ⟨q,hq⟩ := h.charge hp
  have hi := sum_le_sum (hq.item hp hu hs)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_add_distrib,sum_sub_distrib,
    sum_ite_mem F S (fun _ => (1:ℝ)),sum_ite_mem,inter_eq_right.mpr h.subset,sum_const,
    nsmul_eq_mul,mul_one] at hi
  linarith [hq.total hx]


theorem rounded (F : Finset α) (I : α → Finset β) (x : α → ℝ) (b : β → ℕ)
    (hp : ∀ t, 0 ≤ x t) (hs : ∀ t, (I t).card = 3) (hx : ∀ j, load I F x j ≤ b j) :
    ∃ u : α → ℕ, (∀ j, (∑ t ∈ F, if j ∈ I t then u t else 0) ≤ b j) ∧
      (∑ t ∈ F, x t) ≤ ((∑ t ∈ F, u t : ℕ) : ℝ) + F.card*loss := by
  let y t := x t - (⌊x t⌋₊:ℝ)
  let d j := ∑ t ∈ F, if j ∈ I t then ⌊x t⌋₊ else 0
  let r j := b j - d j
  have hy (t) : 0 ≤ y t := sub_nonneg.mpr (Nat.floor_le (hp t))
  have hu (t) : y t ≤ 1 := by unfold y; linarith [Nat.lt_floor_add_one (x t)]
  have he (j) : load I F y j + (d j:ℝ) = load I F x j := by
    simp only [load,y,d,Nat.cast_sum,← sum_add_distrib]
    exact sum_congr rfl fun t _ => by split <;> simp
  have hd (j) : d j ≤ b j := by
    have hn : 0 ≤ load I F y j := sum_nonneg fun t _ => by split <;> simp [hy]
    exact Nat.cast_le.mp ((le_add_of_nonneg_left hn).trans ((he j).le.trans (hx j)))
  have hr (j) : load I F y j ≤ r j := by
    rw [show r j = b j - d j from rfl,Nat.cast_sub (hd j)]
    linarith [he j,hx j]
  obtain ⟨S,h⟩ := exists_selection I y r F
  let u (t : α) := ⌊x t⌋₊ + if t ∈ S then 1 else 0
  refine ⟨u,?_,?_⟩
  · intro j
    have ht : (∑ t ∈ F, if j ∈ I t then u t else 0) = d j + used I S j := by
      have hq := sum_ite_mem F S (fun t => if j ∈ I t then (1:ℕ) else 0)
      rw [inter_eq_right.mpr h.subset] at hq
      rw [used,← hq]
      unfold d
      rw [← sum_add_distrib]
      exact sum_congr rfl fun t _ => by unfold u; split_ifs <;> omega
    rw [ht]
    exact (Nat.add_le_add_left (h.fits j) _).trans_eq (Nat.add_sub_of_le (hd j))
  have ht := h.bound hy hu hs hr
  have hv : (∑ t ∈ F, u t) = (∑ t ∈ F, ⌊x t⌋₊) + S.card := by
    rw [show (∑ t ∈ F, u t) = _ from sum_add_distrib
      (f:=fun t => ⌊x t⌋₊) (g:=fun t => if t ∈ S then 1 else 0),
      sum_ite_mem F S (fun _ => 1),inter_eq_right.mpr h.subset,sum_const,smul_eq_mul,mul_one]
  rw [hv,Nat.cast_add,Nat.cast_sum]
  simp only [y,sum_sub_distrib] at ht
  linarith

end QGCT.Gap.Cover.Priority
