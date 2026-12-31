module

public import QGCT.Gap.DenSlack
public import QGCT.Gap.DenBudget

/-!
# Linear loss in the unnormalized price at alternating budgets

Counting slack at every edge and every neighboring vertex
yields a quantitative obstruction for arbitrary integer prices.
The optimal normalized value itself is an integer.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {k b : ℕ}

variable {u : Edge k → Color → ℕ}

def totalLoss (b : ℕ) (u : Edge k → Color → ℕ) := ∑ i, ∑ j, loss b u i j

theorem Loose.total (h : Loose b u) :
    (∑ e, Graph.row u e) + totalLoss b u = (8*k)*b := by
  have he (e : Edge k) : Graph.row u e + loss b u e.1 e.2 = b :=
    Nat.add_sub_of_le (h.bound _)
  have hs := sum_congr (s₁ := univ) rfl fun e _ => he e
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at hs
  have hc : Fintype.card (Edge k) = 8*k := by simp [Edge,Nat.mul_comm]
  rw [hc,Fintype.sum_prod_type (fun e : Edge k => loss b u e.1 e.2)] at hs
  exact hs

theorem Loose.mismatch_bound (h : Loose b u) :
    (∑ i, mismatch (incoming u b) i) ≤ 3*totalLoss b u := by
  have hs := sum_le_sum (s := univ) fun i _ => h.stage i
  rw [sum_add_distrib,← mul_sum] at hs
  have ht := sum_shift (before b u) (before_zero b u)
  simp only [before_succ] at ht
  have he : (∑ i, loss b u i 6) ≤ totalLoss b u :=
    sum_le_sum fun i _ => single_le_sum (f:=loss b u i) (fun j _ => Nat.zero_le _) (mem_univ 6)
  unfold totalLoss at *
  omega

theorem Loose.bound_loss (h : Loose b u) (hb : 3*b+1 = 2^k) : k ≤ 18*totalLoss b u := by
  have := mismatch_lower hb (incoming u b) (incoming_zero _ _)
  have := h.mismatch_bound
  omega

theorem price_loss (hb : 3*b+1 = 2^k) (p : SubmodPrice (Size k) b) :
    18 * p.value (outputs (graph k).family) + k ≤ 18 * ((graph k).size * b) := by
  obtain ⟨w,hw,hp⟩ := integral_packing_of_price p (graph k).family
  obtain ⟨he,hv⟩ := ((graph k).bound_iff w).mp hw
  have h : Loose b ((graph k).read w) := ⟨(graph k).read_support w,he,hv⟩
  have := h.bound_loss hb
  have := h.total
  rw [graph_size,add_mul]
  rw [(graph k).total] at hp
  omega

theorem relative_loss (hb : 3*b+1 = 2^k) (p : SubmodPrice (Size k) b) :
    450 * p.value (outputs (graph k).family) + poolCost (outputs (graph k).family) ≤
      450 * (poolCost (outputs (graph k).family)*b) := by
  have h := price_loss hb p
  have he : (graph k).size ≤ 25*k := by rw [graph_size,request_size]; omega
  rw [ordinary]
  omega

def alternating : ℕ → ℕ
  | 0 => 0
  | m+1 => 4*alternating m+1

theorem alternating_eq (m : ℕ) : 3*alternating m + 1 = 2^(2*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [alternating,Nat.mul_add 2 m,Nat.mul_one,pow_add,← ih]
    ring

theorem obstruction (m : ℕ) :
    ∃ F : Family (7*(2*m)+4), Nat.card (outputs F) = 17*(2*m)-1 ∧
      maximumPrice (outputs F) = poolCost (outputs F) ∧
      (∀ R N, Slices.Cut.reserveCost (outputs F) R N = N*poolCost (outputs F)) ∧
      ∀ p : SubmodPrice (7*(2*m)+4) (alternating m),
        450*p.value (outputs F) + poolCost (outputs F) ≤
          450*(poolCost (outputs F)*alternating m) := by
  refine ⟨(graph (2*m)).family,?_,?_,?_,relative_loss (alternating_eq m)⟩
  · rw [Chain.outputs_size,request_size]
  · rw [maximum,ordinary]
  intro R N
  rw [ordinary,reserve]

end QGCT.Gap.Cover.Separate.Lists.Dyadic
