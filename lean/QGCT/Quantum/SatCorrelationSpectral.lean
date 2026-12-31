module

public import QGCT.Quantum.SatCorrelationMultiple

/-!
# The residual spectral obstruction at a coherent wire query
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {A Z : Type*} [Fintype A] [Fintype Z]
    {D : Process (BitString n) A Z} [Fintype I]
def Uniform (D : Process (BitString n) A Z) (θ : BitString n → I)
    (M T : ℕ) := D.Offers θ (fun _ _ _ => M) T

lemma Capacity.scaled (hw : Capacity W) (hp : ∀ x, 0 ≤ p x) : ∀ x y, 0 ≤ scaleBy W p x y :=
  fun x y => mul_nonneg (hw.positive x y) (mul_nonneg (hp x) (hp y))

theorem Residual.contrast (hw : Residual W θ h) (p : BitString n → ℝ)
    (hq : Uniform D θ M T) {t : ℕ} (ht : t < T) :
    total (scaleBy W p) (fun x y => ∑ u : A × Z, if D.oracle t x u.1 ≠ D.oracle t y u.1
      then SatNeighbor.contrast (D.state t x) u * SatNeighbor.contrast (D.state t y) u else 0) ≤
        Real.sqrt M * (2 * energy p univ) := by
  let v := fun x u => SatNeighbor.contrast (D.state t x) u
  have hb (u : A × Z) :
      (∑ x, ∑ y, if D.oracle t x u.1 ≠ D.oracle t y u.1 then
        scaleBy W p x y * (v x u * v y u) else 0) ≤
        ∑ x, Real.sqrt M * (p x * v x u)^2 := by
    refine le_trans ?_ (weighted_signal hw.positive hw.symmetric hw.limit hw.same
      (fun x => p x * v x u) (hq t ht u.1))
    refine le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
    simp only [scaleBy]
    split <;> ring
  unfold total
  simp only [mul_sum,mul_ite,mul_zero]
  simp_rw [sum_comm (s:=(univ : Finset (BitString n))) (t:=(univ : Finset (A × Z)))]
  refine (sum_le_sum fun u _ => hb u).trans ?_
  rw [sum_comm,energy,mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hx := contrast_mass (D.state t x)
  rw [D.unit_state,one_pow,mul_one] at hx
  simp only [mul_pow,← mul_sum]
  exact mul_le_mul_of_nonneg_left (le_trans
    (mul_le_mul_of_nonneg_left hx (sq_nonneg (p x))) (mul_comm _ _).le) (Real.sqrt_nonneg _)

theorem Residual.step (hw : Residual W θ h) (hp : ∀ x, 0 ≤ p x)
    (hq : Uniform D θ M T) (hu : D.Public θ T) {t : ℕ} (ht : t < T) :
    D.strain (scaleBy W p) (t+1) ≤ D.strain (scaleBy W p) t +
        4 * Real.sqrt M * energy p univ := by
  have h₀ := hw.contrast p hq ht
  have he := (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (show 2 * (Real.sqrt M * (2 * energy p univ)) = 4 * Real.sqrt M * energy p univ by ring)
  refine le_trans ?_ (add_le_add_right he _)
  rw [Process.strain,Process.strain,← total_scale,← total_plus]
  refine total_mono (hw.toCapacity.scaled hp) fun x y hxy => ?_
  have hx := hw.same x y (left_ne_zero_of_mul hxy)
  rw [Process.state,Process.state,hu.layer t ht x y hx,← map_sub,
    LinearIsometryEquiv.norm_map]
  exact contrast_step _ _ _ _

theorem Residual.progress (hw : Residual W θ h) (hp : ∀ x, 0 ≤ p x)
    (hq : Uniform D θ M T) (hu : D.Public θ T) :
    D.strain (scaleBy W p) T ≤ T * (4 * Real.sqrt M * energy p univ) := by
  induction T with
  | zero =>
    rw [D.common (W:=scaleBy W p) (fun x y h => hu.start x y (hw.same _ _ (left_ne_zero_of_mul h))),
      Nat.cast_zero,zero_mul]
  | succ t ih =>
    have hq' : Uniform D θ M t := fun s hs => hq s (by omega)
    have hu' : D.Public θ t := ⟨hu.start,fun s hs => hu.layer s (by omega),hu.test⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (hw.step hp hq hu (Nat.lt_succ_self t)).trans (add_le_add_left (ih hq' hu') _)

end QGCT.Quantum.SatCorrelation
