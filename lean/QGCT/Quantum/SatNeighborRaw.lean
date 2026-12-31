module

public import QGCT.Quantum.SatNeighborMask

/-!
# The coherent bit model with public information
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum
open scoped Classical BigOperators

variable {b c d a z p m n L k : ℕ}

variable {I K : Type} {f : BitString n → K} {θ : BitString n → I}
    {X A Z : Type*} [Fintype X] [Fintype A] [Fintype Z]
    {e : BitString n → BitString L} {T : ℕ} {δ : ℝ}
namespace Process

variable {D : Process (BitString n) (Fin L) Z}

/-- An average squared-variation charge for arbitrary quantum advice. -/
def advice (D : Process (BitString n) (Fin L) Z) (f : BitString n → K)
    (θ : BitString n → I) := D.strain (mask f θ) 0 / 2^n

/-- For a projection of the public input bits, even with arbitrary quantum
advice and classical side information, the query lower bound is *linear*
in the residual average sensitivity. -/
theorem projected (hp : Projection e) (hq : ∀ t < T, D.oracle t = e)
    (hd : 0 ≤ δ) (hg : ∀ x y, f x ≠ f y → δ ≤ |D.accept T x - D.accept T y|)
    (ht : ∀ x y, θ x = θ y → D.test x = D.test y)
    (hu : ∀ t < T, ∀ x y, θ x = θ y → D.layer t x = D.layer t y) :
    (drift f - drift θ) * separation δ ≤ D.advice f θ + 4 * T := by
  have h := D.fixed (mask_nonneg f θ) (mask_symm _ _) hd
    (fun x y h => hg x y (mask_ne.mp h).2.1) (fun x y h => ht x y (mask_ne.mp h).2.2)
    (fun t ht x y h => hu t ht x y (mask_ne.mp h).2.2)
  have hz (t) (ht : t ∈ range T) : D.access (mask f θ) t ≤ 2^n := by
    have ha := D.limited (mask f θ) t (c:=fun _ => 1) fun x a => by
      rw [hq t (mem_range.mp ht)]
      exact projection_budget hp f θ x a
    simpa [SatTrace.words] using ha
  have hs := h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (sum_le_sum hz) (by norm_num)) _)
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  have h₀ := (mul_le_mul_of_nonneg_right (mask_mass f θ) (separation_nonneg δ)).trans hs
  rw [advice]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^n)
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [h₀]

/-- All free gates, the initial state and the final test can be selected
by an arbitrary classical record, even one computed on the public input. -/
def controlled (e : BitString n → BitString L) (θ : BitString n → I)
    (B : I → BitAlgorithm L Z) : Process (BitString n) (Fin L) Z where
  start x := (B (θ x)).start
  unit x := (B (θ x)).start_unit
  oracle _ := e
  layer t x := (B (θ x)).gates t
  test x := (B (θ x)).effect
  effect x := (B (θ x)).bounded

lemma controlled_accept (B : I → BitAlgorithm L Z) (x : BitString n) (T : ℕ) :
    (controlled e θ B).accept T x = (B (θ x)).accept T (e x) := by
  have h : (controlled e θ B).state T x =
      queryRun (B (θ x)).start (B (θ x)).gates (bitOracle Z (e x)) T := by
    induction T with
    | zero => rfl
    | succ t ih => rw [state,queryRun,ih];rfl
  rw [accept,h];rfl

end Process

def Gap (e : BitString n → BitString L) (θ : BitString n → I)
    (B : I → BitAlgorithm L Z) (T : ℕ) (f : BitString n → K) (δ : ℝ) :=
  ∀ x y, f x ≠ f y → δ ≤ |(B (θ x)).accept T (e x) - (B (θ y)).accept T (e y)|

theorem gap_lower (hp : Projection e) {B : I → BitAlgorithm L Z}
    (hd : 0 ≤ δ) (hg : Gap e θ B T f δ) :
    (drift f - drift θ) * separation δ ≤ 4 * T := by
  have he : (Process.controlled e θ B).strain (mask f θ) 0 = 0 :=
    Process.common _ fun x y h => by simp [Process.controlled,(mask_ne.mp h).2.2]
  have h := Process.projected (D:=Process.controlled e θ B) (f:=f) (θ:=θ) (T:=T) hp
    (fun _ _ => rfl) hd (fun x y h => by
      rw [Process.controlled_accept,Process.controlled_accept]
      exact hg x y h)
    (fun x y h => by simp [Process.controlled,h])
    (fun _ _ x y h => by simp [Process.controlled,h])
  simpa only [Process.advice,he,zero_div,zero_add] using h

end QGCT.Quantum.SatNeighbor
