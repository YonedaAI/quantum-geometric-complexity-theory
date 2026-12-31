module

public import QGCT.Masking.QueryLeadingCutoff

/-!
# Leading constants in one-sided circuit certification

Let n = p+r and 2^p ≤ s < 2^(p+1). For p and r in any fixed
positive ratio range, the minimum nonempty classical one-sided
certificate costs (1+o(1))ps. The coherent cost is (1+o(1))ps/r.
The same classical asymptotic holds for gates and maximum price by
exact budget equivalence. All error estimates are uniform in s.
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

variable {D P p r s N q : ℕ} {X : Type*} [PseudoMetricSpace X] {a b : X}

structure Comparison (e : BitString (p+r) ≃ Fin N) (P s : ℕ) : Prop where
  classical : classicalCost e s ∈ classicalBudgets e s
  coherent : coherentCost (p+r) s ∈ coherentBudgets (p+r) s
  classicalLower : P*(p*s) < (P+1)*classicalCost e s
  classicalUpper : P*classicalCost e s ≤ (P+1)*(p*s)
  coherentLower : P*(p*s) < (P+1)*(r*coherentCost (p+r) s)
  coherentUpper : P*(r*coherentCost (p+r) s) ≤ (P+1)*(p*s)

theorem Comparison.ratio {e : BitString (p+r) ≃ Fin N} (h : Comparison e P s) :
    P^2*classicalCost e s < (P+1)^2*(r*coherentCost (p+r) s) ∧
    P^2*(r*coherentCost (p+r) s) < (P+1)^2*classicalCost e s := by
  constructor
  · linarith only [Nat.mul_le_mul_left P h.classicalUpper,
      Nat.mul_lt_mul_of_pos_left h.coherentLower (Nat.succ_pos P)]
  linarith only [Nat.mul_le_mul_left P h.coherentUpper,
    Nat.mul_lt_mul_of_pos_left h.classicalLower (Nat.succ_pos P)]

theorem compare (e : BitString (p+r) ≃ Fin N) (hP : 0 < P)
    (hp : 15*P ≤ p) (hr : 0 < r) (hs : 0 < s)
    (hc : Patterns (p+r) s (quota P p s 1))
    (hq : Sparse (p+r) s (quota P p s r))
    (ht : (p+14)*s+1 ∈ classicalBudgets e s)
    (hu : Table.Resolving a b (Table.circuits (p+r) s) (limit P p s r) s) :
    Comparison e P s := by
  obtain ⟨E,he,he'⟩ := Entropy.positive hu hs
  have hw : limit P p s r ∈ coherentBudgets (p+r) s :=
    ⟨E,he,fun g hg => he' g ((Table.in_circuits g).mpr hg)⟩
  have h₁ : classicalCost e s ∈ classicalBudgets e s := Nat.sInf_mem ⟨_,ht⟩
  have h₂ : coherentCost (p+r) s ∈ coherentBudgets (p+r) s := Nat.sInf_mem ⟨_,hw⟩
  refine ⟨h₁,h₂,?_,(Nat.mul_le_mul_left _ (Nat.sInf_le ht)).trans (classical_bound hs hp),
    ?_,(limit_iff hP hr).mp (Nat.sInf_le hw)⟩
  · by_contra! h
    obtain ⟨R,x,hx,hR,hS⟩ := h₁
    exact (patterns_iff e).mp hc ⟨R,x,hx,hR,hS.trans
      ((quota_iff (by decide : 0 < 1)).mpr (by rwa [one_mul]))⟩
  by_contra! h
  exact (hq.mono ((quota_iff hr).mpr h)).excludes h₂

theorem sharp (hD : 0 < D) (hP : 0 < P) :
    ∀ᶠ p in atTop, ∀ r s, Band D p r s →
      ∀ N, ∀ e : BitString (p+r) ≃ Fin N, Comparison e P s := by
  have hab := dist_pos.mpr (show (0:ℝ) ≠ 1 from zero_ne_one)
  filter_upwards [lower hD hP,upper hab hD hP,band_room hD 0,
    eventually_ge_atTop (15*P)] with p hl hu hn hp
  intro r s b N e
  obtain ⟨hc,hq⟩ := hl _ _ b
  obtain ⟨hn',_,hr⟩ := hn _ _ b
  exact compare e hP hp b.rpos (by omega) hc hq
    (classical_test e hn' b.lower b.upper
      ((Nat.mul_le_mul_right s (by omega : p+14 ≤ p+15)).trans_lt (b.free hr))) (hu _ _ b)

theorem gram (hab : 0 < dist a b) (hD : 0 < D) (hP : 0 < P) :
    ∀ᶠ p in atTop, ∀ r s, Band D p r s →
      (∀ q, (P+1)*(r*q) ≤ P*(p*s) → ∀ F, Table.circuits (p+r) s ⊆ F →
        (matrix F q).rank = #(masks (p+r) q)) ∧
      Table.Resolving a b (Table.circuits (p+r) s) (limit P p s r) s := by
  filter_upwards [lower hD hP,upper hab hD hP] with p hl hu
  intro r s b
  exact ⟨fun _ hq _ hF => Entropy.saturated
    (((hl _ _ b).2.mono ((quota_iff b.rpos).mpr hq)).faces) hF,hu _ _ b⟩

end Coherent.Leading

end QGCT.Masking
