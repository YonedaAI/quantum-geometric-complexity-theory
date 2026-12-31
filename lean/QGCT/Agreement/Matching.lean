module

public import QGCT.Agreement.Budget

/-!
# Matching sample size for agreement and for invariant experiments
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Agreement

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Masking QGCT.Masking.Rigidity QGCT.Masking.Coherent
open QGCT.Moments QGCT.Voting

variable {n m k d : ℕ} {I : Type*} [Fintype I]

open Filter
variable {s A B : ℕ}

def listScale (s B : ℕ) : ℕ := B^2 * (s * Nat.log 2 s)

theorem upper (hn : 16 ≤ n) (hs : n+1 ≤ s) (B : ℕ) :
    tests n B (circuitBits n s) ≤ 272 * listScale s B := by
  have hp := (Interpolation.bits_scale hn hs).2
  have hh : 1 ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hv : 1 ≤ s * Nat.log 2 s := Nat.mul_pos (by omega) hh
  unfold Interpolation.bits at hp
  have ha : circuitBits n s + n + 1 + 1 ≤ 17*(s * Nat.log 2 s) := by
    rw [mul_assoc] at hp
    omega
  unfold tests Game.samples listScale
  exact (Nat.mul_le_mul_left _ ha).trans_eq (by ring)

theorem Calibration.precise (c : Calibration n s A k) (hB : 2 ≤ B)
    (hb : B ≤ n^A) (hm : 0 < m) (z : Fin m → BitString n) (f : BooleanFunction n)
    (hh : ∀ g, Small s g → ∀ a, Window.stable (tolerance B) m (Window.flags (labelled f z) g a)) :
    listScale s B < 96 * #(support z) := by
  have hd := admissible_length (hb.trans (window_power n A)) c.top
  have hh' := necessary c.enough (height c.enough) hd c.fits hm hB z f hh
  unfold listScale
  linarith only [Nat.mul_le_mul_left (B^2) c.high.le,hh']

theorem Calibration.invariant (c : Calibration n s A k) (hA : 1 ≤ A)
    (hm : 0 < m) (z : Fin m → BitString n) (f : BooleanFunction n)
    (hh : ∀ g, Small s g → 2 * response (halfOrder n) f z g < (m:ℝ)^(2*halfOrder n)) :
    listScale s (n+2) < 864 * #(support z) := by
  have hn := c.enough
  have hb : reduced n ≤ n^A := (show reduced n ≤ n by unfold reduced; omega).trans
    (Nat.le_self_pow (by omega) n)
  have hd := admissible_length (hb.trans (window_power n A)) c.top
  have hh' := moment_necessary hn (height hn) hd c.fits hm
    (by unfold reduced; omega) (half_margin _ _ (fits_order hA c.scale)) hh
  have hn' : n+2 ≤ 3*reduced n := by unfold reduced; omega
  unfold listScale
  linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left hn' 2) c.high.le,hh']

theorem stable_scale (hA : 1 ≤ A) :
    ∀ᶠ n in atTop, ∀ s, 600*A*n ≤ s → s ≤ n^A → ∀ B, 2 ≤ B → B ≤ n^A →
    tests n B (circuitBits n s) ≤ 272 * listScale s B ∧
    (∀ m, 0 < m → ∀ (z : Fin m → BitString n) (f : BooleanFunction n),
      (∀ g, Small s g → ∀ a, Window.stable (tolerance B) m (Window.flags (labelled f z) g a)) →
      listScale s B < 96 * #(support z)) ∧
    ∀ f : BooleanFunction n, reconstruction n B s < Moments.size f →
      Window.Witness (Window.stable (tolerance B)) (tests n B (circuitBits n s)) f (Small s) := by
  filter_upwards [calibration hA] with n hc
  intro s hs hu B hB hb
  obtain ⟨k,c⟩ := hc s hs hu
  have hn := c.enough
  have hs' : n+1 ≤ s := by nlinarith [Nat.mul_le_mul_right n hA]
  exact ⟨upper hn hs' B,fun _ hm => c.precise hB hb hm,
    fun _ => Window.stable_large (tolerance_ok hB).1 (by omega) (tolerance_ok hB).2.2.le⟩

theorem invariant_scale (hA : 1 ≤ A) :
    ∀ᶠ n in atTop, ∀ s, 600*A*n ≤ s → s ≤ n^A →
    tests n (n+2) (circuitBits n s) ≤ 272 * listScale s (n+2) ∧
    (∀ m, 0 < m → ∀ (z : Fin m → BitString n) (f : BooleanFunction n),
      (∀ g, Small s g → 2 * response (halfOrder n) f z g < (m:ℝ)^(2*halfOrder n)) →
      listScale s (n+2) < 864 * #(support z)) ∧
    ∀ f : BooleanFunction n, reconstruction n (n+2) s < Moments.size f →
      Detects (halfOrder n) (tests n (n+2) (circuitBits n s)) f (Small s) := by
  filter_upwards [calibration hA] with n hc
  intro s hs hu
  obtain ⟨k,c⟩ := hc s hs hu
  have hn := c.enough
  have hs' : n+1 ≤ s := by nlinarith [Nat.mul_le_mul_right n hA]
  refine ⟨upper hn hs' _,fun _ hm => c.invariant hA hm,?_⟩
  intro f hf
  rcases fixed_threshold (small_card n s) (by omega : 0 < n+2) (resolves n) f with ⟨v,rfl⟩|h
  · exact False.elim (hf.not_ge (ensemble_bound v))
  exact h
end QGCT.Agreement
