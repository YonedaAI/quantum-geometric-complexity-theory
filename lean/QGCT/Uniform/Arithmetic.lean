module

public import QGCT.Langlands.ArithmeticSinglePlace
public import QGCT.Uniform.Fiber

/-!
# Recovering an amplified verifier signal from a single local factor

We use the same binary phase for every field. Doubling the register
makes the sign of the trace fixed, so that the even powers arising
from tensor induction on several Frobenius cycles are harmless.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix FiniteField PowerSeries
open QGCT.Langlands QGCT.Langlands.Arithmetic
open scoped PowerSeries.WithPiTopology Classical

namespace QGCT.Uniform.Fiber

variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {e : ℕ} [NeZero e] {H : Subgroup (Gal(Extension F p e / F))}
    [Fintype (Gal(Extension F p e / F) ⧸ H)] [DecidableEq (Gal(Extension F p e / F) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)
    {W : Type} [Fintype W] (f : W → Bool) (P : Place F)

def first :=
  coeff 1 (∏' Q : Place F, (probeFactor h s (bipolar f) Q)⁻¹)

theorem euler :
    first h s f = -2 * (Nat.card F : ℂ) * Phase.count f := by
  rw [first,probe_euler_product,coeff_one_probeL,tone]
  ring

def localSize :=
  ‖coeff (Arithmetic.degree P) (probeFactor h s (bipolar f) P)‖

theorem at_place (hp : Odd (Arithmetic.degree P / Nat.gcd H.index (Arithmetic.degree P))) :
    localSize h s f P = (2*(Phase.count f:ℝ)) ^ Nat.gcd H.index (Arithmetic.degree P) := by
  rw [localSize,probeFactor,localFrob,coeff_inverseFactor_degree _ (degree_pos P).ne',
    norm_neg,induce_trace_power (frob_generates F p e)]
  change ‖((probeParameter h (bipolar f) (returnFrob F p e H ^
    (Arithmetic.degree P / Nat.gcd H.index (Arithmetic.degree P)))).val.trace) ^ _‖ = _
  obtain ⟨j,hj⟩ := hp
  rw [hj,map_pow,probeParameter_return,pow_succ,pow_mul,phaseUnit_sq,one_pow,
    one_mul,phaseUnit_val,tone,norm_pow,norm_mul,norm_neg,Complex.norm_natCast]
  simp

theorem insensitive (hp : Even (Arithmetic.degree P / Nat.gcd H.index (Arithmetic.degree P))) (g : W → Bool) :
    probeFactor h s (bipolar f) P = probeFactor h s (bipolar g) P :=
  (probeFactor_eq_iff _ _ _ _ _ _).mpr (Or.inl hp)

def recover (j : ℕ) (u : ℝ) := u^((j:ℝ)⁻¹) / (u^((j:ℝ)⁻¹)+2)

theorem recover_local (hp : Odd (Arithmetic.degree P / Nat.gcd H.index (Arithmetic.degree P))) :
    recover (Nat.gcd H.index (Arithmetic.degree P)) (localSize h s f P) =
      (Phase.count f:ℝ)/((Phase.count f:ℝ)+1) := by
  rw [recover,at_place h s f P hp,Real.pow_rpow_inv_natCast (by positivity)
    (Nat.gcd_pos_of_pos_right _ (degree_pos P)).ne']
  field_simp

theorem recover_global :
    recover 1 (‖first h s f‖ / Nat.card F) =
      (Phase.count f:ℝ)/((Phase.count f:ℝ)+1) := by
  have hp : 0 < (Nat.card F:ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [recover,euler,norm_mul,norm_mul,norm_neg,Complex.norm_natCast,Complex.norm_natCast]
  simp
  field_simp

end QGCT.Uniform.Fiber
