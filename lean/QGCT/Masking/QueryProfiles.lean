module

public import QGCT.Masking.QueryListThreshold
public import QGCT.Moments.Arithmetic
public import QGCT.Moments.Layouts

/-!
# One normalized observable in three different models

The amplified probability can be read from an Euler product, from a
single active local denominator after taking a positive root, or from
the asymptotic tensor transmission price of the marked projector.
Each normalization is given explicitly.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands QGCT.Langlands.Arithmetic
open QGCT.TensorPricing Filter PowerSeries FiniteField
open scoped PowerSeries.WithPiTopology Topology

namespace Coherent.Amplifier

variable {n m : ℕ}

abbrev Meter := (n m : ℕ) → ℕ → ℕ → Probe n m → BooleanFunction n → ℝ

def Reads (A : Meter) : Prop :=
  ∀ {n m : ℕ} (B t : ℕ) (D : Probe n m) (g : BooleanFunction n), 0 < m →
    A n m B t D g = (B:ℝ)^2 * D.gain g t / ((2:ℝ)^n * m^(2*t))

theorem Reads.labelled {A : Meter} (ha : Reads A) (B t : ℕ) (u : BooleanFunction n)
    (z : Fin m → BitString n) (g : BooleanFunction n) (hm : 0 < m) :
    A n m B t (Moments.labelled u z) g = value B t u z g := by
  rw [ha B t (Moments.labelled u z) g hm,labelled_gain]
  rfl

section Arithmetic

variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {e : ℕ} [NeZero e] {H : Subgroup (Gal(Extension F p e / F))}
    [Fintype (Gal(Extension F p e / F) ⧸ H)] [DecidableEq (Gal(Extension F p e / F) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

def eulerMeter : Meter := fun n m B t D g =>
  (B:ℝ)^2 * (-(coeff 1 (∏' P : Place F, (probeFactor h s (D.evenFlag g t) P)⁻¹)).re /
    Nat.card F) / ((2:ℝ)^n * m^(2*t))

theorem reads_euler : Reads (eulerMeter h s) := by
  intro n m B t D g _
  rw [eulerMeter,D.euler_gain h s]
  simp [Complex.mul_re]

def localMeter (P : Place F) : Meter := fun n m B t D g =>
  (B:ℝ)^2 * ‖coeff (degree P) (probeFactor h s (D.evenFlag g t) P)‖ ^
    ((Nat.gcd H.index (degree P):ℝ)⁻¹) / ((2:ℝ)^n * m^(2*t))

theorem reads_local (P : Place F) (hp : Odd (degree P / Nat.gcd H.index (degree P))) :
    Reads (localMeter h s P) := by
  intro n m B t D g _
  rw [localMeter,D.local_gain h s g P hp,Real.pow_rpow_inv_natCast (D.gain_nonneg _)
    (Nat.gcd_pos_of_pos_right _ (degree_pos P)).ne']

theorem blind_local (P : Place F) (hp : Even (degree P / Nat.gcd H.index (degree P)))
    (B t : ℕ) (D : Probe n m) (f g : BooleanFunction n) :
    localMeter h s P n m B t D f = localMeter h s P n m B t D g := by
  unfold localMeter
  rw [D.local_blind h s f P hp D g]

end Arithmetic

section Transmission

variable {X : Type*} [PseudoMetricSpace X] (A : Sites X) (K : Type*) [Field K]

def rate (r : ℕ) : ℝ := limUnder atTop (fun i : ℕ => A.price K (r^i) / i)

theorem rate_label {r : ℕ} (hr : 2 ≤ r) : Real.exp (rate A K r / A.half) = r := by
  rw [rate,(A.power_limit K hr).limUnder_eq,mul_div_cancel_left₀ _ A.half_pos.ne',
    Real.exp_log (by positivity)]

def networkMeter : Meter := fun n m B t D g =>
  (B:ℝ)^2 * (2 * (Real.exp (rate A K (D.level g t) / A.half) - 1)
    - 2^n * (m:ℝ)^(2*t)) / ((2:ℝ)^n * m^(2*t))

theorem reads_network : Reads (networkMeter A K) := by
  intro n m B t D g hm
  rw [networkMeter,rate_label A K (D.level_ge_two g hm),D.level_eq,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_right,D.gain_identity,add_sub_cancel_left]

end Transmission

end Coherent.Amplifier

end QGCT.Masking
