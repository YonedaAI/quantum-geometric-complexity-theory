module

public import QGCT.Masking.QueryDenseShell

/-!
# Dense discrimination and the required expansion norm

The same experiment succeeds on a whole edit sphere. Conversely
every successful experiment through the chosen order must have a
large expansion norm, as does any realization of these probabilities.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise Filter
open scoped Classical

namespace Coherent.Dense

open Cycles (AcceptanceBudget observed)

variable {n m c k t d : ℕ} {a b z : ℝ} {f g : BooleanFunction n}

def Quiet (g : BooleanFunction n) (m c d : ℕ) (z : ℝ) :=
  ∀ f, edits f g ≤ m → ∀ r ≤ d, Cycles.Close f g c r ((2^c/z)^n)

def Detects (g : BooleanFunction n) (m c k : ℕ) (b : ℝ) :=
  ∃ E : Experiment n k, ∀ f, edits f g = m → 1/b^n < distance E c g f

theorem Quiet.normal (h : Quiet g m c d z) (he : edits f g ≤ m) (ht : t ≤ d)
    (xs : Fin t → BitString n) :
    |moment f xs ^ c - moment g xs ^ c| / (2^n)^c ≤ 1/z^n :=
  (Cycles.normalize ..).mpr (h f he t ht xs)

theorem Quiet.small (h : Quiet g m c d z) (hb : 0 < b) (hz : 0 < z)
    (he : edits f g ≤ m) (hk : 2*k ≤ d) {E : Experiment n k}
    (hE : AcceptanceBudget E ((z/b)^n)) : distance E c g f ≤ 1/b^n := by
  rw [distance,abs_sub_comm,Cycles.normalize]
  have hh : (2^c/b)^n = (z/b)^n*(2^c/z)^n := by rw [← mul_pow];congr 1;field_simp
  rw [hh]
  exact hE.control (by positivity) (fun r hr => h f he r (hr.trans hk))

theorem Quiet.large (h : Quiet g m c d z) (hb : 0 < b) (hz : 0 < z)
    (he : edits f g ≤ m) (hk : 2*k ≤ d) {E : Experiment n k}
    (hE : 1/b^n < distance E c g f) {L : ℝ} (hl : AcceptanceBudget E L) : (z/b)^n < L := by
  by_contra! hh
  exact hE.not_ge (h.small hb hz he hk (Cycles.Budget.weaken hl hh))

theorem Quiet.paths (h : Quiet g m c d z) (hb : 0 < b) (hz : 0 < z)
    (he : edits f g ≤ m) (hk : 2*k ≤ d) {E : Experiment n k}
    (hE : 1/b^n < distance E c g f) {B : ℕ → ℝ} (hc : Cycles.Controlled E.U B k) :
    (z/b)^n < Cycles.pathMass E.x B k ^ 2 :=
  h.large hb hz he hk hE (Cycles.budget E hc)

theorem Quiet.adaptive (h : Quiet g m c d z) (hb : 0 < b) (hz : 0 < z)
    (he : edits f g ≤ m) (hk : k ≤ d) (ht : (2:ℝ)^k ≤ (z/b)^n) :
    Cycles.Adaptive f g c k (1/b^n) := by
  intro r hr P
  apply (P.tv_close (ε := 1/z^n) (fun l hl => h.normal he (hl.trans (hr.trans hk)))).trans
  apply (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
  rw [div_pow,le_div_iff₀ (by positivity)] at ht
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr)
    (by positivity : 0 ≤ b^n)).trans ht

theorem Detects.work_bound (h : Detects g m c k b) (hb : 0 < b) (hm : 0 < m) (hl : m ≤ 2^n) :
    2^n < 8 * c * (k:ℝ)^2 * m * b^n := by
  obtain ⟨E,hE⟩ := h
  have hp := Nat.choose_pos hl
  have hi : (sphere g m).Nonempty := card_pos.mp (by rwa [sphere_card])
  have hh := sum_lt_sum_of_nonempty hi (fun f hf => hE f (mem_filter.mp hf).2)
  rw [sum_const,sphere_card,nsmul_eq_mul,mul_one_div] at hh
  have ht := (mul_lt_mul_of_pos_left hh (by positivity : 0 < (2:ℝ)^n)).trans_le
    (sensitivity E g c hm)
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),mul_right_comm _ _ (b^n)] at ht
  exact lt_of_mul_lt_mul_right ht (by positivity)

end Coherent.Dense

end QGCT.Masking
