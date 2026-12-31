module

public import QGCT.Masking.QueryLeadingUniform

/-!
# An entire interval of budgets in truth-table coordinates

For each prescribed multiplicative accuracy there is one exponent
j such that all conclusions hold simultaneously for n^j ≤ s and
s n^j ≤ 2^n. In particular both cost ratios tend to one along every
sequence for which both s and 2^n/s dominate all polynomials.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Leading

open Entropy (classicalCost classicalBudgets coherentCost coherentBudgets)
open Witness

variable {K n P s : ℕ} {X : Type*} [PseudoMetricSpace X] {a b : X}

theorem width_power (hn : 32 ≤ n) (K : ℕ) :
    2^(K*width n) ≤ n^(2*K) := by
  have hh := Nat.pow_pred_clog_lt_self 2 (show 1 < 8*(n+1) by omega)
  have hw : 2^width n ≤ n^2 := by
    rw [← Nat.succ_pred_eq_of_pos (width_pos n),pow_succ]
    unfold width
    nlinarith
  rw [mul_comm K,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left hw _

theorem interior_of_power (hn : 32 ≤ n) (hk : 0 < K)
    (hs : n^(2*K) ≤ s) (hu : s*n^(2*K) ≤ 2^n) :
    ∃ p r, n = p+r ∧ Nat.log 2 s = p ∧ n-Nat.log 2 s = r ∧ Interior K p r s := by
  let p := Nat.log 2 s
  have hp : 2^p ≤ s := Nat.pow_log_le_self _ ((by positivity : 0 < n^(2*K)).trans_le hs).ne'
  have hr : p+K*width n ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    exact (Nat.mul_le_mul hp (width_power hn K)).trans hu
  refine ⟨p,n-p,by omega,rfl,rfl,hk,?_,?_,hp,Nat.lt_pow_succ_log_self (by decide) _⟩
  · rw [Nat.add_sub_of_le (show p ≤ n by omega)]
    exact Nat.le_log_of_pow_le (by decide) ((width_power hn K).trans hs)
  rw [Nat.add_sub_of_le (show p ≤ n by omega)]
  omega

structure Window (a b : X) (P n s : ℕ) : Prop where
  classical : ∀ N (e : BitString n ≃ Fin N),
    classicalCost e s ∈ classicalBudgets e s ∧
    P*(Nat.log 2 s*s) < (P+1)*classicalCost e s ∧
    P*classicalCost e s ≤ (P+1)*(Nat.log 2 s*s)
  coherent : coherentCost n s ∈ coherentBudgets n s ∧
    P*(Nat.log 2 s*s) < (P+1)*((n-Nat.log 2 s)*coherentCost n s) ∧
    P*((n-Nat.log 2 s)*coherentCost n s) ≤ (P+1)*(Nat.log 2 s*s)
  full : ∀ q, (P+1)*((n-Nat.log 2 s)*q) ≤ P*(Nat.log 2 s*s) →
    ∀ F, Table.circuits n s ⊆ F → (matrix F q).rank = #(masks n q)
  test : Table.Resolving a b (Table.circuits n s)
    (limit P (Nat.log 2 s) s (n-Nat.log 2 s)) s

theorem power_range (hab : 0 < dist a b) (hP : 0 < P) :
    ∃ j : ℕ, 0 < j ∧ ∀ n, 32 ≤ n → ∀ s, n^j ≤ s → s*n^j ≤ 2^n → Window a b P n s := by
  obtain ⟨K,hK,hc,hg⟩ := ((eventually_gt_atTop 0).and
    ((Interior.sharp hP).and (Interior.gram hab hP))).exists
  refine ⟨2*K,by omega,?_⟩
  intro n hn s hs hu
  obtain ⟨p,r,rfl,hp,hr,hi⟩ := interior_of_power hn hK hs hu
  have hh := hc _ _ _ hi
  have hw := hh _ (Fintype.equivFin _)
  obtain ⟨hf,ht⟩ := hg _ _ _ hi
  constructor
  · rw [hp]
    exact fun N e => ⟨(hh N e).classical,(hh N e).classicalLower,(hh N e).classicalUpper⟩
  · rw [hr,hp]
    exact ⟨hw.coherent,hw.coherentLower,hw.coherentUpper⟩
  · rw [hr,hp]
    exact hf
  rw [hr,hp]
  exact ht

end Coherent.Leading

end QGCT.Masking
