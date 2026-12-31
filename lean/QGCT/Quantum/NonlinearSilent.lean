module

public import QGCT.Quantum.NonlinearCompress

/-!
# A sharp silent-edge bound for common records of bounded entropy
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

variable {V : Type} [Fintype V]

lemma Price.internal (a : Price θ h) (B : Finset (I → Bool)) (hi : Set.InjOn θ B) :
    2^edges B * (∏ x ∈ B, a.w (θ x)) ≤ a.M^B.card := by
  have ht : ∑ x ∈ B, a.w (θ x) ≤ a.M := by
    rw [← sum_image hi]
    exact (sum_le_sum_of_subset (subset_univ _)).trans a.total
  have hu : ∑ x ∈ B, B.card*a.w (θ x) ≤ B.card*a.M := by
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ ht
  have he := mean_product _ _ _ hu
  rw [prod_mul_distrib,prod_const] at he
  exact (Nat.mul_le_mul_right _ (edge_power B)).trans he

/-- The common record only has to distinguish words inside a residual
fiber. Its joint Shannon cost still bounds all residual-silent edges. -/
lemma Price.silent (a : Price θ h) (u : (I → Bool) → V)
    (hc : ∀ x y, θ x = θ y → u x = u y → x = y) :
    ∑ x, (univ.filter fun i => u (Echo.flip x i) = u x).card ≤ h*volume I := by
  let f (x) := (univ.filter fun i => u (Echo.flip x i) = u x).card
  let B (v) := univ.filter fun x => u x = v
  have h₁ (v) : ∑ x ∈ B v, f x ≤ edges (B v) := by
    apply sum_le_sum
    intro x hx
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hi).2.trans (mem_filter.mp hx).2⟩⟩
  have h₂ (v) : 2^(∑ x ∈ B v, f x)*(∏ x ∈ B v, a.w (θ x)) ≤ a.M^(B v).card := by
    have hi : Set.InjOn θ (B v) := fun x hx y hy e =>
      hc _ _ e ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (h₁ v))).trans
      (a.internal _ hi)
  have h₃ := prod_le_prod (s:=univ) fun v _ => h₂ v
  have h₄ : ∑ v, (B v).card = volume I := by
    simpa [B,volume] using sum_fiberwise univ u (fun _ => (1:ℕ))
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,h₄] at h₃
  unfold B at h₃
  rw [sum_fiberwise univ u f,prod_fiberwise univ u (fun x => a.w (θ x))] at h₃
  exact a.limit h₃


end QGCT.Quantum.Nonlinear
