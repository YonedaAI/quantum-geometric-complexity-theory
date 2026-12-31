module

public import QGCT.Gap.MycPrimal

/-!
# The dual inequality for a stable set of the next graph

Let A be the old vertices and B the shadows in a stable set. A
color of the original graph restricted to B outside A can be
adjoined to A. Average the resulting weight bound over the old
palette to obtain (a−b)w(A)+bw(B) ≤ ab.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

namespace Myc

variable {V I : Type} {G : V → V → Prop} {a b N : ℕ}

def left (J : Set (Next V)) : Set V := {v | old v ∈ J}
def right (J : Set (Next V)) : Set V := {v | shadow v ∈ J}

variable {J : Set (Next V)}

theorem first_stable (h : Stable (edge G) J) : Stable G (left J) :=
  fun u hu v hv => h (old u) hu (old v) hv

theorem extend_stable (h : Stable (edge G) J) {K : Set V} (hk : Stable G K) :
    Stable G (left J ∪ (K ∩ (right J \ left J))) := by
  rintro u (hu | ⟨h₁,h₂,_⟩) v (hv | ⟨h₃,h₄,_⟩)
  · exact first_stable h _ hu _ hv
  · exact h (old u) hu (shadow v) h₄
  · exact h (shadow u) h₂ (old v) hv
  exact hk _ h₁ _ h₃

variable [Fintype V] (R : Ratio G a b)

theorem weight_inter (w : V → ℕ) (K A : Set V) :
    weight (fun v => w v * present v A) K = weight w (K ∩ A) := by
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : v ∈ A <;> by_cases k : v ∈ K <;> simp [present,h,k]

theorem outside (h : Stable (edge G) J) :
    weight R.w (right J \ left J) * b ≤ a * (b-weight R.w (left J)) := by
  apply R.color.bound (fun v => R.w v * present v (right J \ left J))
  intro K hk
  rw [weight_inter]
  have hh := R.stable _ (extend_stable h hk)
  have hd : Disjoint (left J) (K ∩ (right J \ left J)) :=
    Set.disjoint_left.mpr (fun _ he hu => hu.2.2 he)
  rw [weight_union _ _ _ hd] at hh
  omega

theorem joint (h : Stable (edge G) J) :
    (a-b)*weight R.w (left J) + b*weight R.w (right J) ≤ a*b := by
  have he := outside R h
  have hx := R.stable _ (first_stable h)
  have hh : weight R.w (right J) ≤ weight R.w (left J) + weight R.w (right J \ left J) := by
    have hd : Disjoint (left J) (right J \ left J) := Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx)
    rw [← weight_union _ _ _ hd]
    apply weight_mono
    intro v hv
    by_cases h : v ∈ left J
    · exact Or.inl h
    exact Or.inr ⟨hv,h⟩
  have h₁ := Nat.mul_le_mul_left b hh
  have h₂ := Nat.mul_le_mul_right (weight R.w (left J)) R.order
  rw [Nat.mul_sub] at he
  rw [Nat.sub_mul]
  rw [mul_add,mul_comm b (weight R.w (right J \ left J))] at h₁
  have := Nat.mul_le_mul_left a hx
  omega

def weights : Next V → ℕ
  | none => b*b
  | some (.inl v) => (a-b)*R.w v
  | some (.inr v) => b*R.w v

theorem weights_total : ∑ x, weights R x = a*a+b*b := by
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  simp only [weights,← Finset.mul_sum,R.total,← add_mul,Nat.sub_add_cancel R.order]
  exact add_comm _ _

theorem weights_split (J : Set (Next V)) :
    weight (weights R) J = b*b*present none J +
      ((a-b)*weight R.w (left J) + b*weight R.w (right J)) := by
  rw [weight,Fintype.sum_option,Fintype.sum_sum_type,weight,weight,Finset.mul_sum,Finset.mul_sum]
  simp only [weights,mul_assoc]
  congr 2

theorem weights_stable (J : Set (Next V)) (h : Stable (edge G) J) :
    weight (weights R) J ≤ a*b := by
  rw [weights_split]
  by_cases hh : none ∈ J
  · have hr : right J = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun v hv => h none hh (shadow v) hv trivial
    rw [hr,show weight R.w ∅ = 0 by simp [weight,present],show present none J = 1 by
      simp [present,hh],mul_zero,add_zero,mul_one]
    apply (Nat.add_le_add_left (Nat.mul_le_mul_left _ (R.stable _ (first_stable h))) _).trans
    rw [← add_mul,Nat.add_sub_of_le R.order]
  rw [show present none J = 0 by simp [present,hh],mul_zero,zero_add]
  exact joint R h

end Myc

end QGCT.Gap.Slices.Colors
