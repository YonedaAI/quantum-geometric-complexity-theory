module

public import QGCT.Quantum.NonlinearMean

/-!
# An integer certificate for a joint entropy budget
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

variable {I : Type} {P Q R : (I → Bool) → Bool}
    {x y z : I → Bool} {b c : Bool}

open scoped Classical


variable {S F R' : Finset ((I → Bool) → Bool)}

variable [Fintype I] {K : Type} {θ : (I → Bool) → K} {h d : ℕ}

variable [Fintype K]

/-- Under the uniform cube law this is precisely Shannon entropy ≤ h bits,
written without logarithms, division, or any rounding of individual lengths. -/
def EntropyAtMost (θ : (I → Bool) → K) (h : ℕ) :=
  volume I ^ volume I ≤ 2^(h*volume I) * ∏ x, (cell θ (θ x)).card

/-- A subprobability assignment at an arbitrary common integer scale.
Its mean negative log probability on the record is at most h. -/
structure Price (θ : (I → Bool) → K) (h : ℕ) where
  M : ℕ
  pos : 0 < M
  w : K → ℕ
  total : ∑ t, w t ≤ M
  cost : M ^ volume I ≤ 2^(h*volume I) * ∏ x, w (θ x)

def EntropyAtMost.price (e : EntropyAtMost θ h) : Price θ h where
  M := volume I
  pos := volume_pos I
  w := fun t => (cell θ t).card
  total := by
    simpa [cell,volume] using le_of_eq (sum_fiberwise univ θ (fun _ => (1:ℕ)))
  cost := e

def Price.finite (θ : (I → Bool) → K) (e : Fintype.card K ≤ 2^h) : Price θ h where
  M := 2^h
  pos := by positivity
  w := fun _ => 1
  total := by simpa
  cost := by simp [pow_mul]

def Price.append (a : Price θ h) {D : Type} [Fintype D] (z : (I → Bool) → D)
    (hd : Fintype.card D ≤ 2^d) : Price (fun x => (θ x,z x)) (h+d) where
  M := a.M * 2^d
  pos := Nat.mul_pos a.pos (by positivity)
  w := fun t => a.w t.1
  total := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,smul_eq_mul,← mul_sum]
    rw [mul_comm a.M]
    exact Nat.mul_le_mul hd a.total
  cost := by
    rw [mul_pow,add_mul,pow_add,pow_mul (2 : ℕ) d]
    exact (Nat.mul_le_mul_right _ a.cost).trans (mul_right_comm _ _ _).le

lemma Price.limit (a : Price θ h) {k : ℕ}
    (hk : 2^k*(∏ x, a.w (θ x)) ≤ a.M^volume I) : k ≤ h*volume I := by
  have hp : 0 < ∏ x, a.w (θ x) := Nat.pos_of_mul_pos_left
    ((Nat.pow_pos a.pos).trans_le a.cost)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right (hk.trans a.cost) hp)


end QGCT.Quantum.Nonlinear
