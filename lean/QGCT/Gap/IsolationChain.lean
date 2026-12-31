module

public import QGCT.Gap.IsolationOr

/-!
# Repeated disjunctions over arbitrary ground functions

A disjunction on m new independent blocks costs exactly
eleven additional binary gates per block. The price
increases by at most ten and one half per block.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {e : Vertex ⊕ Fin r ≃ Fin n} {R : BitString r → Prop}
  {i j l h : Vertex} {p q : Row} {s t a b : BitString r}

variable {B : First P f e}

variable {g : Wire r}


def next (r : ℕ) : Vertex ⊕ Fin r ≃ Fin (r+7) :=
  (Equiv.sumComm Vertex (Fin r)).trans finSumFinEquiv

def chain (g : Wire r) : (m : ℕ) → Wire (r+7*m)
  | 0 => g
  | m+1 => joined (next (r+7*m)) (chain g m)

theorem joined_nonstatic (e : Vertex ⊕ Fin r ≃ Fin n) (hg : ¬ Static g) :
    ¬ Static (joined e g) := by
  obtain ⟨a,ha⟩ := nonstatic_values hg false
  obtain ⟨b,hb⟩ := nonstatic_values hg true
  rintro ⟨c,hc⟩
  have h₁ := congrFun hc (install e (ground 7) a)
  have h₂ := congrFun hc (install e (ground 7) b)
  simp [joined,show seven (ground 7) = false by decide,ha,hb] at h₁ h₂
  simp_all

theorem chain_nonstatic (hg : ¬ Static g) (m : ℕ) : ¬ Static (chain g m) := by
  induction m with
  | zero => exact hg
  | succ m ih => rw [chain]; exact joined_nonstatic _ ih

theorem chain_exact (hg : ¬ Static g) (m : ℕ) :
    binarySize (chain g m) = binarySize g + 11*m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chain,joined_exact _ (chain_nonstatic hg m),ih,Nat.mul_succ,← Nat.add_assoc]

theorem chain_size (hg : ¬ Static g) (m : ℕ) :
    binarySize g + 11*m ≤ poolCost {chain g m} ∧
    poolCost {chain g m} ≤ poolCost {g} + 11*m := by
  have hh := ordinary (chain g m)
  rw [← optimalPrice_singleton,chain_exact hg] at hh
  refine ⟨hh,?_⟩
  clear hh
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [chain,Nat.mul_succ 11 m,← Nat.add_assoc]
    have h := (joined_size (next (r+7*m)) (chain_nonstatic hg m)).2
    rw [← optimalPrice_singleton,← optimalPrice_singleton] at h
    exact h.trans (Nat.add_le_add_right ih _)

theorem chain_batch (g : Wire r) (m N : ℕ) :
    batchCost {chain g m} N + m*(N/2) ≤ batchCost {g} N + N*(11*m) := by
  induction m with
  | zero => simp [chain]
  | succ m ih =>
    have hb := joined_batch (next (r+7*m)) (chain g m) N
    rw [chain,Nat.succ_mul m (N/2),Nat.mul_succ 11 m,Nat.mul_add N (11*m) 11]
    omega

theorem chain_price (g : Wire r) (m : ℕ) :
    maximumPrice {chain g m} ≤ maximumPrice {g} + (21*(m:ℝ))/2 := by
  induction m with
  | zero => simp [chain]
  | succ m ih =>
    rw [chain,Nat.cast_succ]
    apply (joined_price _ _).trans
    linarith only [ih]

theorem chain_gap (hg : ¬ Static g) (m : ℕ) :
    maximumPrice {chain g m} + (binarySize g:ℝ) + (m:ℝ)/2 ≤
    (poolCost {chain g m}:ℝ) + maximumPrice {g} := by
  have hh : (binarySize g:ℝ) + 11*(m:ℝ) ≤ poolCost {chain g m} := by
    exact_mod_cast (chain_size hg m).1
  linarith only [hh,chain_price g m]

end QGCT.Gap.PairTests.Isolation
