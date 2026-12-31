module

public import QGCT.Window.Readout
public import QGCT.Langlands.ArithmeticSinglePlace

/-!
# Half-trace test at a single constant-field place
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Window

open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Batch QGCT.Masking QGCT.Moments QGCT.Voting

variable {n m q s : ℕ} {f : BooleanFunction n} {H : BooleanFunction n → Prop}

open Matrix FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic
open scoped PowerSeries.WithPiTopology

variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {e : ℕ} [NeZero e] {G : Subgroup (Gal(Extension F p e / F))}
    [Fintype (Gal(Extension F p e / F) ⧸ G)] [DecidableEq (Gal(Extension F p e / F) ⧸ G)]
    (h : 2 ∣ Nat.card G) (u : CosetSection G)

theorem trace_half (b : Fin m → Bool) :
    2 * ‖(Phase.matrix b).trace‖ < m ↔ Moderate b := by
  have he : (Phase.matrix b).trace = ((m - 2 * (Phase.count b : ℝ) : ℝ) : ℂ) := by
    simp [Phase.trace_eq]
  rw [he, Complex.norm_real, Real.norm_eq_abs, ← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), abs_lt]
  unfold Moderate
  constructor
  · rintro ⟨hl,hu⟩
    have hl' : (m:ℝ) < 4 * (Phase.count b : ℝ) := by linarith
    have hu' : 4 * (Phase.count b : ℝ) < 3 * m := by linarith
    exact ⟨by exact_mod_cast hl',by exact_mod_cast hu'⟩
  rintro ⟨hl,hu⟩
  have hl' : (m:ℝ) < 4 * (Phase.count b : ℝ) := by exact_mod_cast hl
  have hu' : 4 * (Phase.count b : ℝ) < 3 * m := by exact_mod_cast hu
  constructor <;> linarith

def euler : Reading := fun m b =>
  2 * ‖coeff 1 (∏' Q : Place F, (probeFactor h u b Q)⁻¹)‖ < (Nat.card F:ℝ)*m

theorem euler_iff (b : Fin m → Bool) : euler h u m b ↔ Moderate b := by
  have hp : 0 < (Nat.card F:ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [euler,probe_euler_product,coeff_one_probeL,norm_mul,Complex.norm_natCast,
    mul_left_comm,mul_lt_mul_iff_right₀ hp,trace_half]

theorem reliable_euler : Reliable (euler h u) where
  accepts _ b hb := (euler_iff h u b).mpr hb
  excludes hm hb := reliable_balanced.excludes hm ((euler_iff h u _).mp hb)

def localTest (Q : Place F) : Reading := fun m b =>
  (2:ℝ)^Nat.gcd G.index (degree Q) * ‖coeff (degree Q) (probeFactor h u b Q)‖ <
    (m:ℝ)^Nat.gcd G.index (degree Q)

theorem local_norm (Q : Place F) (hq : Odd (degree Q / Nat.gcd G.index (degree Q)))
    (b : Fin m → Bool) :
    ‖coeff (degree Q) (probeFactor h u b Q)‖ =
      ‖(Phase.matrix b).trace‖ ^ Nat.gcd G.index (degree Q) := by
  rw [probeFactor,localFrob,coeff_inverseFactor_degree _ (degree_pos Q).ne',
    norm_neg,induce_trace_power (frob_generates F p e)]
  change ‖((probeParameter h b (returnFrob F p e G ^
    (degree Q / Nat.gcd G.index (degree Q)))).val.trace) ^ _‖ = _
  obtain ⟨j,hj⟩ := hq
  rw [hj,map_pow,probeParameter_return,pow_succ,pow_mul,phaseUnit_sq,
    one_pow,one_mul,phaseUnit_val,norm_pow]

theorem local_iff (Q : Place F) (hq : Odd (degree Q / Nat.gcd G.index (degree Q)))
    (b : Fin m → Bool) : localTest h u Q m b ↔ Moderate b := by
  rw [localTest,local_norm h u Q hq,← mul_pow,pow_lt_pow_iff_left₀
    (by positivity) (by positivity) (Nat.gcd_pos_of_pos_right _ (degree_pos Q)).ne',trace_half]

theorem reliable_local (Q : Place F) (hq : Odd (degree Q / Nat.gcd G.index (degree Q))) :
    Reliable (localTest h u Q) where
  accepts _ b hb := (local_iff h u Q hq b).mpr hb
  excludes hm hb := reliable_balanced.excludes hm ((local_iff h u Q hq _).mp hb)

theorem local_criterion (Q : Place F) (hq : Odd (degree Q / Nat.gcd G.index (degree Q))) :
    (¬ NP encBits ⊆ PPolyOn encBits) ↔
      ∃ D : Description, Ordinary (localTest h u Q) D.language.slice :=
  (reliable_local h u Q hq).np_criterion
end QGCT.Window
