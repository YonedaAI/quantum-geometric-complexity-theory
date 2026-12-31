module

public import QGCT.Lacunary.Descent
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Tactic.Ring

/-!
# Secant directions of a polynomial zero set
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset Filter Topology MvPolynomial

namespace QGCT.Lacunary

variable {ι : Type*} {S : Finset ι} {v x : ι → ℝ}

def slope (S : Finset ι) (v x : ι → ℝ) (p : MvPolynomial ι ℚ) :=
  ∑ i ∈ S, v i * aeval x (pderiv i p)

theorem slope_X (hv : ∀ i, i ∉ S → v i = 0) (j : ι) : slope S v x (X j) = v j := by
  unfold slope
  rw [sum_eq_single j]
  · simp
  · intro i _ hn
    simp [pderiv_X_of_ne (Ne.symm hn)]
  intro h
  simp [hv j h]

theorem slope_mul (p q : MvPolynomial ι ℚ) :
    slope S v x (p*q) = slope S v x p * aeval x q + aeval x p * slope S v x q := by
  simp only [slope,pderiv_mul,map_add,map_mul,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem polynomial_limit {y : ℕ → ι → ℝ} (hy : Tendsto y atTop (𝓝 x))
    (p : MvPolynomial ι ℚ) : Tendsto (fun n => aeval (y n) p) atTop (𝓝 (aeval x p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using
      (tendsto_const_nhds (x := algebraMap ℚ ℝ a) (f := (atTop : Filter ℕ)))
  | add p q h g => simpa only [map_add] using h.add g
  | mul_X p i h => simpa only [map_mul,aeval_X] using h.mul (tendsto_pi_nhds.mp hy i)

theorem difference (hv : ∀ i, i ∉ S → v i = 0) {y : ℕ → ι → ℝ} {u : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (hu : Tendsto u atTop (𝓝 0)) (p : MvPolynomial ι ℚ) :
    ∃ z : ℕ → ℝ, Tendsto z atTop (𝓝 (slope S v x p)) ∧
      ∀ n, aeval (y n + u n • v) p = aeval (y n) p + u n * z n := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨fun _ => 0,?_,by simp⟩
    simp [slope]
  | add p q hp hq =>
    obtain ⟨a,ha,h⟩ := hp
    obtain ⟨b,hb,g⟩ := hq
    refine ⟨fun n => a n + b n,?_,fun n => ?_⟩
    · simpa only [slope,map_add,mul_add,sum_add_distrib] using ha.add hb
    rw [map_add,h,g,map_add]; ring
  | mul_X p i hp =>
    obtain ⟨a,ha,h⟩ := hp
    refine ⟨fun n => a n * (y n i + u n * v i) + aeval (y n) p * v i,?_,fun n => ?_⟩
    · rw [slope_mul,slope_X hv,aeval_X]
      simpa only [zero_mul,add_zero] using (ha.mul ((tendsto_pi_nhds.mp hy i).add
        (hu.mul_const (v i)))).add ((polynomial_limit hy p).mul_const (v i))
    simp only [map_mul,h,aeval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem tangent (hv : ∀ i, i ∉ S → v i = 0) {y : ℕ → ι → ℝ} {u : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (hu : Tendsto u atTop (𝓝 0))
    {p : MvPolynomial ι ℚ}
    (h : ∃ᶠ n in atTop, u n ≠ 0 ∧ aeval (y n) p = 0 ∧ aeval (y n + u n • v) p = 0) :
    slope S v x p = 0 := by
  obtain ⟨z,hz,he⟩ := difference hv hy hu p
  apply tendsto_nhds_unique_of_frequently_eq hz tendsto_const_nhds
  refine h.mono fun n h => ?_
  obtain ⟨hu',hp,hq⟩ := h
  rw [he,hp,zero_add] at hq
  exact (mul_eq_zero.mp hq).resolve_left hu'

end QGCT.Lacunary
