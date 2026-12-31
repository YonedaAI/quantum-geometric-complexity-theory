module

public import QGCT.Quantum.NonlinearPrice

/-!
# The information carried by independent affine coordinates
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

/-- If code value t restricts the possible words to a 2^(-k_t) fraction
of the cube, the mean of k_t cannot exceed the entropy budget. -/
lemma Price.capacity (a : Price θ h) (k : K → ℕ)
    (hk : ∀ t, 2^(k t)*(cell θ t).card ≤ volume I) :
    (∑ x, k (θ x)) ≤ h*volume I := by
  let f := fun x => 2^(k (θ x))*a.w (θ x)
  have hf (t : K) : ∑ x ∈ cell θ t, f x ≤ volume I*a.w t := by
    calc
      _ = ∑ _x ∈ cell θ t, 2^(k t)*a.w t :=
        sum_congr rfl fun x he => by simp only [f,cell_iff.mp he]
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,← mul_assoc,mul_comm _ (2 ^ k t)]
        exact Nat.mul_le_mul_right _ (hk t)
  have hu := sum_le_sum (s:=univ) fun t _ => hf t
  unfold cell at hu
  rw [sum_fiberwise univ θ f,← mul_sum] at hu
  have hv : ∑ x, f x ≤ (univ : Finset (I → Bool)).card*a.M := by
    rw [card_univ]
    exact hu.trans (Nat.mul_le_mul_left _ a.total)
  have hh := mean_product _ _ _ hv
  unfold f at hh
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,card_univ] at hh
  exact a.limit hh

lemma activity_upper (hs : Independent S) (a : Price θ h) : activity θ S ≤ h*volume I :=
  a.capacity (fun t => (fixed θ S t).card) (fixed_packing hs θ)

theorem independent_bound (hs : Independent S) (a : Price θ h)
    (hv : ∀ Q ∈ S, volume I ≤ 4*(visible θ Q).card) : S.card ≤ 4*h := by
  apply Nat.le_of_mul_le_mul_right _ (volume_pos I)
  linarith only [activity_lower hv,activity_upper hs a]


end QGCT.Quantum.Nonlinear
