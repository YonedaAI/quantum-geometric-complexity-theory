module

public import QGCT.Masking.QueryFreeHybrid

/-!
# Variable positive numbers of XOR factors

For eventual tolerance at most the reciprocal truth-table size,
the sufficient order scale is proportional to the number of factors.
A query-order obstruction and polynomial precision obstruction hold
independently for arbitrary polynomially bounded factor counts.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Free

variable {C T : ℕ → ℕ} {e : ℕ → ℝ} {n c t B : ℕ}
    {ε δ : ℝ} {f g : BooleanFunction n}

theorem Agrees.mono (h : Agrees f g c t ε) (he : ε ≤ δ) :
    Agrees f g c t δ := fun E => (h E).trans he

theorem any_zero (he : 0 ≤ ε) : Agrees f g 0 t ε := by
  intro E
  simpa [Dense.distance,Cycles.observed,Cycles.row] using he

def Keeps (C T : ℕ → ℕ) (e : ℕ → ℝ) :=
  Magnitude.Preserves (Checks C T e) size ∨ Magnitude.Preserves (Checks C T e) batchSize

theorem Keeps.weak (h : Keeps C T e) (F G : Tables)
    (hf : ∀ᶠ n in atTop, Agrees (F n) (G n) (C n) (T n) (e n))
    (hg : PolynomiallyBounded (fun n => size (G n))) :
    PolynomiallyBounded (fun n => batchSize (F n)) := by
  rcases h with hs|hs
  · exact batch_poly_of_size ((hs F G hf).mpr hg)
  exact (hs F G hf).mpr (batch_poly_of_size hg)

theorem Keeps.positive (h : Keeps C T e) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    ∀ᶠ n in atTop, 0 < C n := by
  let R n := if C n = 0 then 0 else 2*T n
  obtain ⟨F,G,ha,hg,_,hf⟩ := exists_scale_test R
  have hh : ∀ᶠ n in atTop, Agrees (F n) (G n) (C n) (T n) (e n) := by
    filter_upwards [he] with n hn
    by_cases hz : C n = 0
    · rw [hz]
      exact any_zero hn
    have hs := (ha n).agreement
    rw [show R n = 2*T n from ite_eq_right hz] at hs
    exact (of_close ((same_of_agreement hs).close (le_refl 0)) _).mono (by simpa)
  obtain ⟨d,hd⟩ := (hf.mp (h.weak _ _ hh (easyBudget_poly.mono_of_le hg))).resolves_even
  filter_upwards [hd] with n hn
  have hp := hn.pos
  by_contra! hz
  simp [R,Nat.eq_zero_of_le_zero hz] at hp

theorem Keeps.adequate (h : Keeps C T e) (hc : PolynomiallyBounded C)
    (ht : PolynomiallyBounded T) (he : ∀ᶠ n in atTop, 0 ≤ e n) :
    Coherent.Adequate T e := by
  let u n := e n / (C n:ℝ)
  have hh : Coherent.Weak T u := by
    intro F G hf hg
    apply h.weak F G _ hg
    filter_upwards [hf,h.positive he] with n hn hp
    simpa only [u,mul_div_cancel₀ _ (by positivity : (C n:ℝ) ≠ 0)] using of_close hn (C n)
  obtain ⟨ho,p,hp,hu⟩ := hh.adequate ht (he.mono fun _ hn => by unfold u; positivity)
  refine ⟨ho,fun n => p n * C n,by fun_prop,?_⟩
  filter_upwards [hu,h.positive he] with n hn hl
  rw [Nat.cast_mul]
  rw [show u n = e n / C n from rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hn
  exact hn

theorem budget_variable (hr : QGCT.Moments.Resolves n B (t/(c+c+4))) (hB : 0 < B) :
    cost n * 2^(n*(c+c)) ≤ B^(2*t) := by
  apply (budget hr c).trans
  rw [← pow_mul,mul_left_comm]
  exact Nat.pow_le_pow_right hB (Nat.mul_le_mul_left _ (Nat.mul_div_le ..))

def paid (n c B s : ℕ) :=
  Cycles.paid n (c+c) B s + reconstruction n B (s+6*(n+1))

theorem Agrees.variable (h : Agrees f g c t ε) (hn : 2 ≤ n) (hc : 0 < c)
    (he : ε ≤ 1/2^n) (hB : 2 ≤ B) (hr : QGCT.Moments.Resolves n B (t/(c+c+4))) :
    size f ≤ paid n c B (size g) ∧ batchSize f ≤ paid n c B (batchSize g) := by
  have hp : 0 < B := by omega
  have ht := (hr.pos.trans_le (Nat.div_le_self ..))
  rcases (show c = 1 ∨ 2 ≤ c by omega) with hc|hc
  · subst c
    have hu : QGCT.Moments.Resolves n B t :=
      hr.trans (Nat.pow_le_pow_right hp (Nat.mul_le_mul_left _ (Nat.div_le_self ..)))
    have hh : 2*ε*2^n ≤ (B:ℝ)^2 := by
      have hl : (2:ℝ) ≤ B := by exact_mod_cast hB
      nlinarith [(le_div_iff₀ (by positivity)).mp he]
    obtain ⟨h₁,h₂⟩ := (one_iff.mp h).transfer hp hu hh
    exact ⟨h₁.trans (Nat.le_add_left ..),h₂.trans (Nat.le_add_left ..)⟩
  have hN : (4:ℝ) ≤ 2^n :=
    (show (4:ℝ) ≤ 2^2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hn)
  obtain ⟨h₁,h₂⟩ := h.bounds (gap hN hc he) ht le_rfl hp (budget_variable hr hp)
  exact ⟨h₁.trans (Nat.le_add_right ..),h₂.trans (Nat.le_add_right ..)⟩

theorem variable_scale (hc : PolynomiallyBounded C) (hp : ∀ᶠ n in atTop, 0 < C n)
    (ht : Scale (fun n => T n / (C n + C n + 4))) (he : ∀ᶠ n in atTop, e n ≤ 1/2^n) :
    Cycles.Both (Checks C T e) := by
  obtain ⟨d,hd⟩ := ht.resolves_even
  let B n := n^d + 2
  have hh (x y : Tables) (h : ∀ᶠ n in atTop, Agrees (x n) (y n) (C n) (T n) (e n)) :
      ∀ᶠ n in atTop, size (x n) ≤ paid n (C n) (B n) (size (y n)) ∧
        batchSize (x n) ≤ paid n (C n) (B n) (batchSize (y n)) := by
    filter_upwards [h,hd,he,eventually_ge_atTop 2,hp] with n ha hr hl hn hu
    exact ha.variable hn hu hl (Nat.le_add_left ..)
      (hr.trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _))
  have hb : PolynomiallyBounded B := by unfold B; fun_prop
  have hs {s : ℕ → ℕ} (h : PolynomiallyBounded s) :
      PolynomiallyBounded (fun n => paid n (C n) (B n) (s n)) := by
    have h₁ := Cycles.paid_poly (c := fun n => C n + C n) (by fun_prop) hb h
    have h₂ := reconstruction_poly (s := fun n => s n + 6*(n+1)) (by fun_prop) hb
    unfold paid
    fun_prop
  rw [Cycles.both_iff]
  intro x y h
  have hx := hh x y h
  have hy := hh y x (h.mono fun _ hn => Agrees.symm hn)
  exact ⟨⟨fun u => (hs u).mono (hy.mono fun _ hn => hn.1),
    fun u => (hs u).mono (hx.mono fun _ hn => hn.1)⟩,
    ⟨fun u => (hs u).mono (hy.mono fun _ hn => hn.2),
    fun u => (hs u).mono (hx.mono fun _ hn => hn.2)⟩⟩

end Coherent.Free

end QGCT.Masking
