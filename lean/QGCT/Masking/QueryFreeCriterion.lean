module

public import QGCT.Masking.QueryFreeVariable

/-!
# The exact geometric noise threshold for unrestricted coherent measurements

For bounded factor count C and polynomial query budget T, simultaneous
control of all binary coherent effects on the XOR of independently
translated tables at error b⁻ⁿ preserves polynomial size exactly when
C is eventually positive, T dominates n/log n, and b ≥ 2.
The identical criterion holds for the maximum submodular price.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Free

variable {C T : ℕ → ℕ} {b : ℝ} {c d : ℕ}

theorem geometric_iff (hb : 0 < b) : Coherent.Precise (fun n => 1/b^n) ↔ 2 ≤ b := by
  constructor
  · rintro ⟨p,hp,hu⟩
    by_contra! hl
    obtain ⟨n,hn,hh⟩ := (hu.and (Noise.growth_geometric
      (p := fun n => p n + 1) (by fun_prop) ((one_lt_div hb).mpr hl))).exists
    rw [div_pow,Nat.cast_add,Nat.cast_one] at hh
    dsimp only at hn
    rw [one_div,inv_mul_eq_div] at hn
    linarith
  refine fun h => ⟨fun _ => 1,by fun_prop,Eventually.of_forall fun n => ?_⟩
  dsimp only
  rw [Nat.cast_one,one_div,inv_mul_eq_div,div_le_one (by positivity)]
  exact pow_le_pow_left₀ (by norm_num) h _

theorem scaled (hc : ∀ᶠ n in atTop, C n ≤ d) (ht : Scale T) :
    Scale (fun n => T n / (C n + C n + 4)) := by
  have hp : PolynomiallyBounded (fun n => 2^(n/(T n+1))) := ht
  apply (show PolynomiallyBounded (fun n => (2^(n/(T n+1)) * 2)^(d+d+4)) by fun_prop).mono
  filter_upwards [hc] with n hn
  rw [← pow_succ,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (T n / (C n + C n + 4)))
  apply (Nat.div_mul_le_self ..).trans
  rw [mul_assoc]
  have hh : T n+1 ≤ (C n + C n + 4) * (T n / (C n + C n + 4) + 1) :=
    Nat.lt_mul_div_succ _ (by omega)
  have hu := hh.trans (Nat.mul_le_mul_right _ (show C n + C n + 4 ≤ d+d+4 by omega))
  exact (Nat.lt_mul_div_succ n (Nat.succ_pos (T n))).le.trans
    ((mul_comm ..).le.trans (Nat.mul_le_mul_left _ hu))

def Effective (C T : ℕ → ℕ) (b : ℝ) :=
  (∀ᶠ n in atTop, 0 < C n) ∧
    (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => (T n:ℝ)) ∧ 2 ≤ b

theorem Keeps.necessary (h : Keeps C T (fun n => 1/b^n)) (hb : 0 < b)
    (hc : PolynomiallyBounded C) (ht : PolynomiallyBounded T) :
    Effective C T b := by
  have he : ∀ᶠ n : ℕ in atTop, 0 ≤ 1/b^n := Eventually.of_forall fun _ => by positivity
  obtain ⟨hs,hp⟩ := h.adequate hc ht he
  exact ⟨h.positive he,hs,(geometric_iff hb).mp hp⟩

theorem Effective.sufficient (h : Effective C T b) (hc : ∀ᶠ n in atTop, C n ≤ d) :
    Cycles.Both (Checks C T (fun n => 1/b^n)) := by
  apply variable_scale ((show PolynomiallyBounded (fun _ => d) by fun_prop).mono hc)
    h.1 (scaled hc ((scale_iff_bigO T).mpr h.2.1))
  exact Eventually.of_forall fun n => one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) h.2.2 _)

theorem bounded (hb : 0 < b) (hc : ∀ᶠ n in atTop, C n ≤ d) (ht : PolynomiallyBounded T) :
    let M := Checks C T (fun n => 1/b^n)
    (Magnitude.Preserves M size ↔ Effective C T b) ∧
    (Magnitude.Preserves M batchSize ↔ Effective C T b) := by
  have hp : PolynomiallyBounded C := (show PolynomiallyBounded (fun _ => d) by fun_prop).mono hc
  exact ⟨⟨fun h => Keeps.necessary (.inl h) hb hp ht,fun h => (h.sufficient hc).1⟩,
    ⟨fun h => Keeps.necessary (.inr h) hb hp ht,fun h => (h.sufficient hc).2⟩⟩

theorem classify (hc : 0 < c) (hb : 0 < b) (ht : PolynomiallyBounded T) :
    let M := Checks (fun _ => c) T (fun n => 1/b^n)
    let ok := (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => (T n:ℝ)) ∧ 2 ≤ b
    (Magnitude.Preserves M size ↔ ok) ∧
    (Magnitude.Preserves M batchSize ↔ ok) := by
  have he : ∀ᶠ _ : ℕ in atTop, c ≤ c := Eventually.of_forall fun _ => le_rfl
  simpa [Effective,hc] using bounded (C := fun _ => c) hb he ht

end Coherent.Free

end QGCT.Masking
