module

public import QGCT.Masking.QueryTaggedTail
public import QGCT.Masking.QueryInterpolationCost

/-!
# Support and cost tests for the tagged family

A common pairwise power bound gives estimates on local arithmetic data,
adaptive classical transcripts and the support of coherent tests.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField Noise Filter
open Cslib.Circuits QGCT.Voting
open scoped Classical

namespace Coherent.Tagged

open Coherent.Dense (distance)
open Coherent.Dense.Quadratic (bits Sparse amount amount_sq)

variable {n j m d c k q : ℕ} {f g : BooleanFunction n} {b z μ : ℝ}

theorem Close.normal (h : Close f g c d z) (hj : c ≤ j) (hm : m ≤ d)
    (xs : Fin m → BitString n) :
    |moment f xs ^ j - moment g xs ^ j| / (2^n)^j ≤ 1/z^n :=
  (Cycles.normalize ..).mpr (h j hj m hm xs)

theorem Close.adaptive (h : Close f g c d z) (hj : c ≤ j) (hb : 0 < b) (hz : 0 < z)
    (hk : k ≤ d) (ht : (2:ℝ)^k ≤ (z/b)^n) : Cycles.Adaptive f g j k (1/b^n) := by
  intro r hr P
  apply (P.tv_close (ε := 1/z^n) (fun l hl => h.normal hj (hl.trans (hr.trans hk)))).trans
  apply (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
  rw [div_pow,le_div_iff₀ (by positivity)] at ht
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr)
    (by positivity : 0 ≤ b^n)).trans ht

theorem Close.lower (h : Close f g c d z) (hj : c ≤ j) (hz : 2 < z)
    (hμ : μ * Real.log 2 < 2 * Real.log (z/2)) (hk : 2*k ≤ d)
    {E : Experiment n k} (hE : 1/(2:ℝ)^n < distance E j g f)
    {p : ℕ → ℕ} (hp : Sparse E q p) : μ*n < bits k q p := by
  have ht : 0 < z := by linarith
  have hu : (z/2)^n < amount k q p := by
    by_contra! hh
    apply hE.not_ge
    rw [distance,abs_sub_comm,Cycles.normalize]
    rw [show (2^j/2:ℝ)^n = (z/2)^n*(2^j/z)^n by rw [← mul_pow];congr 1;field_simp]
    have hp' : Cycles.AcceptanceBudget E ((z/2)^n) := Cycles.Budget.weaken hp.bound hh
    exact hp'.control (by positivity)
      (fun r hr => h j hj r (hr.trans hk))
  have hl := pow_lt_pow_left₀ hu (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [amount_sq] at hl
  have hv := Real.log_lt_log (by positivity) hl
  rw [Real.log_pow,Real.log_pow,Real.log_pow] at hv
  push_cast at hv
  apply lt_of_mul_lt_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  linarith only [hv,mul_le_mul_of_nonneg_left hμ.le (Nat.cast_nonneg (α := ℝ) n)]

section Places

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H)

theorem Close.local_close {D : ℕ → ℕ} (ht : Close f g c d z) (hz : 0 < z) (hd : D n ≤ d) :
    Mixed.places h s u (Dense.places H c D) z n f g := by
  rw [Mixed.places_eq h s u _ hz]
  rintro r _ ⟨P,hP,hA,rfl⟩ xs
  obtain ⟨hr,hc⟩ := hP hA
  exact ht.normal hc (hr.trans hd) xs

end Places

theorem table_size (u v : BooleanFunction n) : size (table u v) ≤ size u + size v + 8 := by
  let a := fun x : BitString (n+2) => x 0
  let b := fun x : BitString (n+2) => rest x 0
  let r := fun x : BitString (n+2) => rest (rest x)
  have ha : size a ≤ 0 := (Synthesis.of_mem (s := inputs (n+2)) (f := a) ⟨0,rfl⟩).complexity_le
  have hb : size b ≤ 0 := (Synthesis.of_mem (s := inputs (n+2)) (f := b)
      ⟨(0 : Fin (n+1)).succ,rfl⟩).complexity_le
  have hu : size (u ∘ r) ≤ size u := complexity_select u (fun i => i.succ.succ)
  have hv : size (v ∘ r) ≤ size v := complexity_select v (fun i => i.succ.succ)
  have hh : size (fun x => a x ^^ v (r x)) ≤ size v + 4 :=
    (Boolean.complexity_xor_le a (v ∘ r)).trans ((Nat.add_le_add_right
      (Nat.add_le_add ha hv) 4).trans (by simp))
  apply (Interpolation.select_size b (u ∘ r) (fun x => a x ^^ v (r x))).trans
  omega

def cost (n d : ℕ) :=
  1+(2*d+1)*(n+Oscillation.cost n (width d)+4)+Oscillation.cost n (width d)+8

theorem poly {D : ℕ → ℕ} (h : PolynomiallyBounded D) :
    PolynomiallyBounded (fun n => cost n (D n)) := by
  have hh := (Oscillation.poly (show PolynomiallyBounded (fun n => width (D n))
    by unfold width;fun_prop)).1
  unfold cost
  fun_prop

theorem easy {A : Finset (BitString n)} {v : BooleanFunction n} (ha : #A = 2*d+1)
    (hv : size v ≤ Oscillation.cost n (width d)) :
    size (table (broadcast A v) v) ≤ cost n d := by
  have hu := (Cycles.row_bounds v (Recovery.labels A)).1 hv
  apply (table_size ..).trans
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ hv
  simpa only [broadcast,ha] using hu

end Coherent.Tagged

end QGCT.Masking
