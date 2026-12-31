module

public import QGCT.Gap.TwistLink

/-!
# Exact weights at every dyadic multiple

The partial binary value at position i is multiplied by the
remaining power of two. In global coordinates the next step
halves the value or first adds a full budget. In the oriented
coordinates this is always an ordinary halving.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r k b : ℕ}

variable {o : Mode k} {u : Edge k → Color → ℕ}

def code (o : Mode k) : Path k :=
  Fin.induction (motive := fun _ => ℕ) 1 (fun i a => a + 2^i.val*digit (o i))

@[simp] theorem code_zero (o : Mode k) : code o 0 = 1 := rfl

theorem code_succ (o : Mode k) (i : Fin k) :
    code o i.succ = code o i.castSucc + 2^i.val*digit (o i) := Fin.induction_succ _ _ _

def exactValue (o : Mode k) (m : ℕ) (i : Fin (k+1)) :=
  m * 2^(k-i.val) * code o i

@[simp] theorem value_zero (o : Mode k) (m : ℕ) : exactValue o m 0 = m*2^k := by
  simp [exactValue]

theorem value_step (o : Mode k) (m : ℕ) (i : Fin k) :
    2 * exactValue o m i.succ =
      exactValue o m i.castSucc + m*2^k*digit (o i) := by
  have he : k - i.castSucc.val = k - i.succ.val + 1 := by simp; omega
  have ht : 2^(k-i.succ.val) * 2 * 2^i.val = (2:ℕ)^k := by
    rw [← pow_succ,← pow_add,show k-i.succ.val+1+i.val = k by simp; omega]
  rw [exactValue,exactValue,code_succ,he,pow_succ]
  linear_combination m * digit (o i) * ht

theorem value_bound (o : Mode k) (m : ℕ) (i : Fin (k+1)) : exactValue o m i ≤ m*2^k := by
  induction i using Fin.induction with
  | zero => rw [value_zero]
  | succ i ih =>
    have h := value_step o m i
    cases hi : o i <;> simp [digit,hi] at h <;> omega

structure Solution (o : Mode k) (b : ℕ) (z : Path k) : Prop where
  initial : z 0 = b
  bound : ∀ i, z i ≤ b
  step : ∀ i : Fin k, 2*z i.succ = z i.castSucc + b*digit (o i)
  first : ∀ i, i.val = 0 → o i = false

theorem solvable (o : Mode k) (h : ∀ i, i.val = 0 → o i = false) (m : ℕ) :
    Solution o (m*2^k) (exactValue o m) :=
  ⟨value_zero _ _,value_bound _ _,value_step _ _,h⟩

variable {z : Path k}

def localValue (o : Mode k) (b : ℕ) (z : Path k) (i : Fin k) :=
  reflect (o i) b (z i.succ)

def previousValue (o : Mode k) (b : ℕ) (z : Path k) (i : Fin k) :=
  reflect (flag o i.castSucc) b (z i.castSucc)

namespace Solution

variable (h : Solution o b z)
include h

theorem double (i : Fin k) :
    2*localValue o b z i = reflect (o i) b (z i.castSucc) := by
  have ht := h.step i
  have := h.bound i.castSucc
  have := h.bound i.succ
  cases hi : o i <;> simp [localValue,reflect,digit,hi] at ht ⊢ <;> omega

theorem twice (i : Fin k) : 2 * localValue o b z i ≤ b := by
  rw [h.double,reflect]
  have := h.bound i.castSucc
  split <;> omega

theorem prior_le (i : Fin k) : previousValue o b z i ≤ b := by
  rw [previousValue,reflect]
  have := h.bound i.castSucc
  split <;> omega

theorem initial_red (i : Fin k) (hi : i.val = 0) : 2 * localValue o b z i = b := by
  rw [h.double,h.first i hi,show i.castSucc = 0 from Fin.ext hi,h.initial]
  rfl

end Solution

end QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist
