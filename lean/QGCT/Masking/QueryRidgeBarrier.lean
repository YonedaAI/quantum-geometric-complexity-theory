module

public import QGCT.Masking.QueryRidgeScale

/-!
# One sparse experiment separating every hard point on the sphere

The detector uses c+1 queries to the XOR of c translates. The same
reference imposes a linear lower bound on the support costs of
every experiment detecting even one point at any higher power.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Dense.Ridge

open Quadratic (Requires Sparse bits)

variable {c n d m k q : ℕ} {μ z : ℝ} {g f : BooleanFunction n} {D : ℕ → ℕ}

theorem rate_possible (hc : 2 ≤ c) (hz : 2 < z) (he : z^2 < 2^(c+1)) :
    ∃ a : ℝ, 1 < a ∧ a < Real.sqrt 2 ∧ rate a (c-1) * z < 2^c := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  have hl : (Real.sqrt 2)^c * z < 2^(c+1) := by
    simpa only [show max 1 (2/(z:ℝ)) = 1 from max_eq_left
        ((div_le_iff₀ (by linarith)).mpr (by linarith)),rate,base,max_eq_left root_gt.le,one_mul]
      using margin (by omega : 0 < c) (by linarith : 1 < z) he
  have hp : 0 < z := by linarith
  obtain ⟨a,ha,hh⟩ := exists_between (lt_min root_gt ((one_lt_div (by positivity)).mpr hl))
  obtain ⟨hr,ht⟩ := lt_min_iff.mp hh
  refine ⟨a,ha,hr,?_⟩
  rw [Nat.succ_sub_one,rate,base,max_eq_left hr.le,mul_assoc]
  exact (lt_div_iff₀ (by positivity)).mp ht

theorem barriers (hc : 2 ≤ c) (hμ : 0 ≤ μ) (hl : μ < (c:ℝ)-1) :
    ∃ z a : ℝ, 2 < z ∧ 1 < a ∧ a < Real.sqrt 2 ∧
      ∀ D, PolynomiallyBounded D → ∃ G : Tables, PolynomiallyBounded (fun n => size (G n)) ∧
      ∀ v : ℝ, 1 < v → v^2 < a → ∀ᶠ n in atTop,
        Sphere (G n) ⌊a^n⌋₊ c (c+1) (D n) 2 z v ∧
        SparseDetects (G n) ⌊a^n⌋₊ c ∧ Requires (G n) ⌊a^n⌋₊ c (D n + 2*(c+1)) μ := by
  obtain ⟨z,hz,hz',hr⟩ := Quadratic.choose_rate hμ hl
  obtain ⟨a,ha,ha',hh⟩ := rate_possible hc hz hz'
  refine ⟨z,a,hz,ha,ha',?_⟩
  intro D hd
  obtain ⟨G,hG,hE⟩ := profile (by omega) ha ha' (by linarith : 0 < z) hh hd
  refine ⟨G,hG.easy,?_⟩
  intro v hv he
  have hp : a < 2 := ha'.trans (by rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num)
  filter_upwards [hG.spheres hv he hp,hE] with n hn hu
  exact ⟨hn,hu,Quadratic.required hn.tail hz hr⟩

theorem monomial (h : Requires g m c d μ) (hf : Noise.edits f g ≤ m)
    (hk : 2*k ≤ d) {E : Experiment n k} (he : 1/(2:ℝ)^n < distance E c g f)
    (hu : Quadratic.Intervening E.U (k-1) (fun _ => 0)) (hq : ((q+4*k:ℕ):ℝ) ≤ μ*n) :
    2^q < #{i | E.x i ≠ 0} := by
  by_contra! hs
  have hh := h f hf c le_rfl k hk E he q _ ⟨hs,hu⟩
  exact hh.not_ge (by simpa [bits] using hq)

theorem three (hd : PolynomiallyBounded D) :
    ∃ G : Tables, PolynomiallyBounded (fun n => size (G n)) ∧ ∀ᶠ n in atTop,
      Sphere (G n) ⌊(9/8:ℝ)^n⌋₊ 2 3 (D n) 2 (5/2) (21/20) ∧
      SparseDetects (G n) ⌊(9/8:ℝ)^n⌋₊ 2 ∧
      Requires (G n) ⌊(9/8:ℝ)^n⌋₊ 2 (D n+6) (3/5) := by
  have hl : 9/8 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)];norm_num
  have hh : rate (9/8) (2-1) * (5/2) < 2^2 := by
    rw [rate,base,max_eq_left hl.le,show 2-1 = (1:ℕ) by decide,pow_one]
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨G,hG,hE⟩ := profile (c := 2) (by decide) (by norm_num) hl (by norm_num) hh hd
  refine ⟨G,hG.easy,?_⟩
  have hr : (3/5:ℝ)*Real.log 2 < 2*Real.log (5/2/2) := by
    have hu := Real.log_lt_log (by norm_num : 0 < (2:ℝ)^3)
      (by norm_num : (2:ℝ)^3 < (5/2/2)^10)
    rw [Real.log_pow,Real.log_pow] at hu
    push_cast at hu
    linarith
  filter_upwards [hG.spheres (v := 21/20) (by norm_num) (by norm_num) (by norm_num),hE] with n hn hu
  exact ⟨hn,hu,Quadratic.required hn.tail (by norm_num) hr⟩

end Coherent.Dense.Ridge

end QGCT.Masking
