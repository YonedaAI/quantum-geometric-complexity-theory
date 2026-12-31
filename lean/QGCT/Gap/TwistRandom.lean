module

public import QGCT.Gap.Fractional

/-!
# Independent rounding with a prescribed mean

The only probability identities needed here are finite
weighted sums, linearity and independence of the bits.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.RandomRound

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {α β : Type} [Fintype α] [DecidableEq α]

structure Trial (α : Type) where
  p : α → ℝ
  pos : ∀ i, 0 ≤ p i
  le : ∀ i, p i ≤ 1

namespace Trial

variable (t : Trial α)

def rate (i : α) (b : Bool) := if b then t.p i else 1-t.p i

def mass (x : α → Bool) := ∏ i, t.rate i (x i)

def mean (f : (α → Bool) → ℝ) := ∑ x, t.mass x * f x

omit [DecidableEq α] in
theorem mass_pos (x : α → Bool) : 0 ≤ t.mass x := by
  apply prod_nonneg
  intro i _
  unfold rate
  split
  · exact t.pos i
  exact sub_nonneg.mpr (t.le i)

theorem mass_total : ∑ x, t.mass x = 1 := by
  rw [show (∑ x, t.mass x) = ∏ i, ∑ b, t.rate i b from (Fintype.prod_sum t.rate).symm]
  simp [rate]

theorem monotone (f g : (α → Bool) → ℝ) (h : ∀ x, f x ≤ g x) : t.mean f ≤ t.mean g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (t.mass_pos x)

@[simp] theorem const (c : ℝ) : t.mean (fun _ => c) = c := by
  simp [mean,← sum_mul,mass_total]

theorem add (f g : (α → Bool) → ℝ) :
    t.mean (fun x => f x + g x) = t.mean f + t.mean g := by
  simp [mean,mul_add,sum_add_distrib]

theorem sub (f g : (α → Bool) → ℝ) :
    t.mean (fun x => f x - g x) = t.mean f - t.mean g := by
  simp [mean,mul_sub,sum_sub_distrib]

theorem interchange (s : Finset β) (f : (α → Bool) → β → ℝ) :
    t.mean (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, t.mean (fun x => f x i) := by
  simp only [mean,mul_sum]
  exact sum_comm

theorem event (s : Finset α) (b : Bool) :
    t.mean (fun x => ∏ i ∈ s, if x i = b then 1 else 0) = ∏ i ∈ s, t.rate i b := by
  let w (i : α) (c : Bool) := t.rate i c *
    if i ∈ s then (if c = b then 1 else 0 : ℝ) else 1
  have h (x : α → Bool) : ∏ i, w i (x i) =
      t.mass x * ∏ i ∈ s, if x i = b then 1 else 0 := by
    simp only [w,prod_mul_distrib,prod_ite_mem,univ_inter,mass]
  have he (i : α) : ∑ c, w i c = if i ∈ s then t.rate i b else 1 := by
    by_cases hi : i ∈ s <;> cases b <;> simp [hi,w,rate]
  have ht := Fintype.prod_sum w
  simp only [he,prod_ite_mem,univ_inter,h] at ht
  exact ht.symm

def coin (x : α → Bool) (i : α) : ℕ := if x i then 1 else 0

theorem average_coin (i : α) : t.mean (fun x => (coin x i : ℝ)) = t.p i := by
  simpa [coin,rate] using t.event {i} true

end Trial

end QGCT.Gap.Cover.RandomRound
