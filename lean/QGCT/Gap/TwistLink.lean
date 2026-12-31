module

public import QGCT.Gap.TwistLocal

/-!
# The connector transmits either a value or its complement

In global coordinates the recurrence adds exactly one
budget at every reflected stage. Missing edge weights
control the total error in this recurrence.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r k b : ℕ}

variable {o : Mode k} {u : Edge k → Color → ℕ}

def reflect (a : Bool) (b q : ℕ) := if a then b-q else q

def state (o : Mode k) (b : ℕ) (u : Edge k → Color → ℕ) (r : Fin (k+1)) :=
  reflect (flag o r) b (incoming u b r)

@[simp] theorem state_zero (o : Mode k) (b : ℕ) (u : Edge k → Color → ℕ) :
    state o b u 0 = b := by simp [state,reflect]

@[simp] theorem state_succ (o : Mode k) (b : ℕ) (u : Edge k → Color → ℕ) (i : Fin k) :
    state o b u i.succ = reflect (o i) b (u (i,6) 1) := by simp [state]

namespace Fits

variable (h : Fits o b u)
include h

theorem bounded (r : Fin (k+1)) : state o b u r ≤ b := by
  induction r using Fin.cases with
  | zero => rw [state_zero]
  | succ i =>
    rw [state_succ,reflect]
    have := component h.bound (i,6) 1
    split <;> omega

theorem connector (ho : ∀ i : Fin k, i.val = 0 → o i = false) (i : Fin k) :
    Nat.dist (reflect (o i) b (state o b u i.castSucc)) (u (i,5) 0) ≤
      loss b u i 5 + loss b u i 7 + before b u i.castSucc := by
  have hp : u (i,5) 2 = 0 := h.support _ _ (by simp [graph,list])
  have := h.edge i 5
  by_cases hi : i.val = 0
  · have hz : u (i,5) 1 = 0 := h.support _ _ (by simp [graph,list,hi])
    have he : i.castSucc = 0 := Fin.ext hi
    rw [he,state_zero,ho _ hi,reflect,Nat.dist]
    simp
    omega
  obtain ⟨j,he⟩ := previous i hi
  have h₀ := h.capacity (link i.castSucc) 0
  have h₁ := h.capacity (link i.castSucc) 1
  have h₂ := h.capacity (link i.castSucc) 2
  rw [internal _ _ _ _ he] at h₀ h₁ h₂
  rw [he,state_succ,before_succ,Nat.dist]
  have hr : u (i,7) 1 = 0 := h.support _ _ (by simp [graph,list])
  have := h.edge i 7
  have := h.edge j 6
  cases hi' : o i <;> cases hj : o j <;>
    simp [warp,sign,he,hi',hj,reflect] at h₀ h₁ h₂ ⊢ <;> omega

theorem at_stage (ho : ∀ i : Fin k, i.val = 0 → o i = false) (i : Fin k) :
    Nat.dist (lhs o b (state o b u) i) (rhs (state o b u) i) ≤
      3 * (∑ j, loss b u i j) + before b u i.castSucc := by
  have hx := h.local_error i
  have he := h.connector ho i
  have ht := h.bounded i.castSucc
  have hu := component h.bound (i,6) 1
  rw [lhs,rhs,sum8,state_succ]
  cases hi : o i <;> simp [Nat.dist,reflect,digit,hi] at he ⊢ <;> omega

theorem total :
    (∑ e, Graph.row u e) + totalLoss b u = (8*k)*b := by
  have he (e : Edge k) : Graph.row u e + loss b u e.1 e.2 = b :=
    Nat.add_sub_of_le (h.bound _)
  have hs := sum_congr (s₁ := univ) rfl fun e _ => he e
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hs
  have hc : Fintype.card (Edge k) = 8*k := by simp [Edge,Nat.mul_comm]
  rw [hc,Fintype.sum_prod_type (fun e : Edge k => loss b u e.1 e.2)] at hs
  exact hs

theorem accumulated (ho : ∀ i : Fin k, i.val = 0 → o i = false) :
    error o b (state o b u) ≤ 4*totalLoss b u := by
  have hs := sum_le_sum (s := univ) fun i _ => h.at_stage ho i
  rw [sum_add_distrib,← mul_sum] at hs
  have ht := sum_shift (before b u) (before_zero b u)
  simp only [before_succ] at ht
  have he : (∑ i, loss b u i 6) ≤ totalLoss b u :=
    sum_le_sum fun i _ => single_le_sum (f:=loss b u i) (fun j _ => Nat.zero_le _) (mem_univ 6)
  unfold totalLoss at *
  unfold error
  omega

end Fits

end QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist
