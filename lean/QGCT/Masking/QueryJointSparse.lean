module

public import QGCT.Masking.QueryJointPower

/-!
# The simultaneous converse for variable power and query schedules

A sparse experiment has scalar acceptance mass at most 2^(2t)√S.
The strict margin on each discarded power absorbs that factor. A
single interpolation pair handles the retained powers exactly.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Joint

open Magnitude (Tests Signed Enough)
open Mixed (Schedule Band pair)

variable {M N T : Tests} {U V : ℕ → Set ℕ} {A : ℕ → ℕ → Set ℕ}
    {j d n c : ℕ} {a b : ℝ}

open Dense.Quadratic (Sparse amount)

variable {W : Schedule} {Q D : ℕ → ℕ} {u : ℝ}

theorem overhead (hq : Sparsify.Geometric Q a) (ha : 1 ≤ a) (hb : 0 < b)
    (hd : ∀ j, ∀ᶠ n in atTop, j*D n ≤ n) (hu : Real.sqrt a*b < u) :
    ∀ᶠ n in atTop, ∀ t ≤ D n, amount t (Q n) (fun _ => 0) ≤ (u/b)^n := by
  obtain ⟨C,hC,hq⟩ := hq
  have hu' : Real.sqrt a < u/b := (lt_div_iff₀ hb).mpr hu
  have hv : 1 < u/b / Real.sqrt a :=
    (one_lt_div (by positivity)).mpr hu'
  have hx : ∀ j, ∀ᶠ n in atTop, j*(4*D n) ≤ n := by
    intro j
    filter_upwards [hd (j*4)] with n hn
    rwa [← mul_assoc]
  have hu₀ : 0 < u := lt_trans (by positivity) hu
  filter_upwards [hq,Mixed.subexp hx hv,
    Noise.growth_geometric (p := fun _ => ⌈C⌉₊) (by fun_prop) hv] with n hn hh hc
  intro t ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sparsify.amount_sq,pow_add,← pow_mul (u/b),mul_comm n,pow_mul (u/b)]
  have ht' := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.mul_le_mul_left 4 ht)).trans hh
  apply (mul_le_mul hn.2 ht' (by positivity) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((Nat.le_ceil C).trans hc) (by positivity : 0 ≤ a^n))
    (by positivity : 0 ≤ (u/b/Real.sqrt a)^n)).trans
  rw [← mul_pow,← mul_pow]
  exact le_of_eq (by
    congr 1
    have hs : (Real.sqrt a)^2 = a := Real.sq_sqrt (by positivity)
    field_simp
    nlinarith)

theorem sparse_tolerates (hq : Sparsify.Geometric Q a) (ha : 1 ≤ a) (hb : 0 < b)
    (hw : Mixed.PrefixSmall W (Real.sqrt a*b)) :
    Tolerates (Mixed.admitted (Mixed.doubled W) (Real.sqrt a*b)) (sparse W Q b) := by
  obtain ⟨D,hd,hD⟩ := hw
  have hdp : PolynomiallyBounded D :=
    (show PolynomiallyBounded (fun n : ℕ => n) by fun_prop).mono
      (by filter_upwards [hd 1] with n hn; simpa only [one_mul] using hn)
  have hx : 0 < Real.sqrt a*b := by positivity
  obtain ⟨j,hj,he⟩ := Mixed.cutoff (Real.sqrt a*b)
  obtain ⟨u,hu,hh⟩ := Mixed.margin hj
  have hp := hx.trans hu
  obtain ⟨w,hw,hb'⟩ := tail hp hh
  refine ⟨w,hw,fun n => 2*D n,by fun_prop,?_⟩
  filter_upwards [hD,overhead hq ha hb hd hu] with n hn hm
  intro f g hs hband t c hc E hE
  rw [Dense.distance,abs_sub_comm]
  by_cases h : 0 < c ∧ j < c
  · have ht := hn t c hc h.1 (lt_of_not_ge fun hm => h.2.not_ge ((he c h.1).mpr hm))
    rw [Cycles.normalize,show (2^c/b)^n = (u/b)^n * (2^c/u)^n by
      rw [← mul_pow];congr 1;field_simp]
    apply Cycles.AcceptanceBudget.control (E := E) (Cycles.Budget.weaken hE.bound (hm t ht))
      (by positivity)
    exact fun d hd xs => (Cycles.normalize ..).mp
      (hb' hband d (hd.trans (Nat.mul_le_mul_left _ ht)) c h.2 xs)
  have hl : ∀ d ≤ 2*t, ∀ xs : Fin d → BitString n, moment f xs ^ c = moment g xs ^ c := by
    intro d hd xs
    rcases Nat.eq_zero_or_pos c with rfl|hc'
    · rw [pow_zero,pow_zero]
    exact congrArg (·^c) (hs d ⟨c,⟨t,hd,hc⟩,hc',(he c hc').mp (by omega)⟩ xs)
  rw [Cycles.observed_eq E hl,sub_self,abs_zero,zero_div]
  positivity

theorem supported (hq : Sparsify.Geometric Q a) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hw : Mixed.PrefixSmall W (Real.sqrt a*b)) :
    Criterion (Mixed.admitted (Mixed.doubled W) (Real.sqrt a*b)) (sparse W Q b) :=
  ⟨sparse_transfers hq ha hb,sparse_tolerates hq ha (by linarith) hw⟩

end Coherent.Joint

end QGCT.Masking
