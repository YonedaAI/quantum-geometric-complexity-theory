module

public import QGCT.Gap.TwistCount

/-!
# The endpoint and the signed local errors determine all orientations

Multiply each recurrence by its place value. After cancellation,
the starting value and the weighted error determine the binary
value of the sequence of choices.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r k b : ℕ}

abbrev Mode (k : ℕ) := Fin k → Bool
abbrev Path (k : ℕ) := Fin (k+1) → ℕ

def digit (v : Bool) : ℕ := if v then 1 else 0

def sumBits (w : Fin k → ℕ) := ∑ i, 2^i.val * w i

def total (o : Mode k) := sumBits (fun i => digit (o i))

theorem total_succ (o : Mode (k+1)) : total o =
    digit (o 0) + 2*total (fun i : Fin k => o i.succ) := by
  unfold total sumBits
  rw [Fin.sum_univ_succ,mul_sum]
  simp [pow_succ',Nat.mul_assoc]

theorem unique : Function.Injective (total (k:=k)) := by
  induction k with
  | zero => exact fun _ _ _ => funext fun i => Fin.elim0 i
  | succ k ih =>
    intro o p he
    rw [total_succ,total_succ] at he
    have h₀ : o 0 = p 0 := by
      cases ho : o 0 <;> cases hp : p 0 <;> first | rfl | simp [digit,ho,hp] at he; omega
    rw [h₀] at he
    have ht : (fun i : Fin k => o i.succ) = fun i : Fin k => p i.succ :=
      ih (by omega)
    funext i
    induction i using Fin.cases with
    | zero => exact h₀
    | succ j => exact congrFun ht j

def lhs (o : Mode k) (b : ℕ) (z : Path k) (i : Fin k) :=
  z i.castSucc + b*digit (o i)

def rhs (z : Path k) (i : Fin k) := 2*z i.succ

def excess (o : Mode k) (b : ℕ) (z : Path k) : Places k → ℕ
  | .inl i => lhs o b z i - rhs z i
  | .inr i => rhs z i - lhs o b z i

def error (o : Mode k) (b : ℕ) (z : Path k) :=
  ∑ i, Nat.dist (lhs o b z i) (rhs z i)

theorem mismatch_count (o : Mode k) (b : ℕ) (z : Path k) :
    ∑ i, excess o b z i = error o b z := by
  rw [Fintype.sum_sum_type]
  simp only [excess,error,Nat.dist,sum_add_distrib]

theorem telescope (z : Path k) : sumBits (fun i => z i.castSucc) + 2^k*z (Fin.last k) =
    z 0 + sumBits (rhs z) := by
  have h := Fin.sum_univ_castSucc (fun i : Fin (k+1) => 2^i.val * z i)
  rw [Fin.sum_univ_succ] at h
  simpa only [sumBits,rhs,Fin.val_last,Fin.val_castSucc,Fin.val_zero,Fin.val_succ,pow_succ,
    pow_zero,one_mul,Nat.mul_assoc] using h.symm

theorem balance (o : Mode k) (b : ℕ) (z : Path k) (hz : z 0 = b) :
    2^k*z (Fin.last k) + sumBits (fun i => excess o b z (.inl i)) =
      b+b*total o + sumBits (fun i => excess o b z (.inr i)) := by
  have he : sumBits (fun i => z i.castSucc) + b*total o +
      sumBits (fun i => excess o b z (.inr i)) =
      sumBits (rhs z) + sumBits (fun i => excess o b z (.inl i)) := by
    unfold total sumBits
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.mul_left_comm b,← Nat.mul_add,← Nat.mul_add,← Nat.mul_add]
    apply congrArg
    simp only [excess,lhs]
    omega
  have ht := telescope z
  rw [hz] at ht
  omega

end QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist
