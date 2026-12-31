module

public import QGCT.Quantum.SatBandDistinct

/-!
# A cubic tradeoff for distinct shared formula costs
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatBand

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

open SatConditional SatTrail SatContrast

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

variable {d Z N : ℝ}

lemma budget (hp : Projection e) (hc : Calibrated C d N Z)
    (hN : 0 < N) (hd : d ≤ drift (response C e)) (P : Finset (Pins C)) :
    3*d*Z ≤ 4*((P.card+1)*N + volume C e N P) := by
  obtain ⟨F,hf⟩ := schedule_exists C e (signals C) (threshold Z) univ
  have hh := demand hf hp hc hN hd
  linarith only [hh,erase hf hp hN.le Z P]

/-- For every clipping level beyond the average gate budget per unit
of sensitivity, count only the true shared gates left after deletion. -/
theorem cubic (hp : Projection e) (hd : d ≤ drift (response C e)) (h₀ : 0 < d)
    (hc : (2*C.size+1:ℝ) ≤ d*N) (P : Finset (Pins C)) :
    27 * d^4 * N ≤ 64 * (2*C.size+1:ℝ) * ((P.card+1)*N + volume C e N P)^3 := by
  have hN := pos_of_mul_pos_right ((by positivity : 0 < (2*C.size+1:ℝ)).trans_le hc) h₀.le
  obtain ⟨Z,hZ⟩ := calibrate C hc
  exact cube hZ h₀.le (budget hp hZ hN hd P)

lemma base_cost (hp : Projection e) (hd : d ≤ drift (response C e))
    (h₀ : 0 < d) (he : 4*(2*C.size+1:ℝ)*(P.card+1) ≤ d^2) :
    d ≤ 2 * totalCost C e P := by
  let N := (2*C.size+1:ℝ)/d
  have hh : d*N = (2*C.size+1:ℝ) := mul_div_cancel₀ _ h₀.ne'
  have hc : Calibrated C d N 1 := ⟨le_rfl,by rw [hh,one_pow,mul_one]⟩
  have hu := budget hp hc (by unfold N; positivity) hd P
  have hv : 4*(P.card+1)*N ≤ d := by
    apply le_of_mul_le_mul_left _ h₀
    linarith only [he,congrArg (((P.card:ℝ)+1) * ·) hh]
  linarith only [hu,hv,volume_le (C:=C) (e:=e) (P:=P) (N:=N)]

/-- Optimizing the clipping level bounds the actual sum of minimum
formula costs. The minimum is taken after applying the projection. -/
theorem fourth (hp : Projection e) (hd : d ≤ drift (response C e))
    (h₀ : 0 < d) (he : 4*(2*C.size+1:ℝ)*(P.card+1) ≤ d^2) :
    d^4 ≤ 16 * (2*C.size+1:ℝ)*(P.card+1)*(totalCost C e P:ℝ)^2 := by
  let S := (totalCost C e P:ℝ)
  let U := (P.card:ℝ)+1
  let N := S/(2*U)
  have hs : d ≤ 2*S := base_cost hp hd h₀ he
  have ht : 0 < S := by linarith only [hs,h₀]
  have hu : 0 < U := by unfold U; positivity
  have hn : 2*U*N = S := mul_div_cancel₀ _ (by positivity)
  have hN : (2*C.size+1:ℝ) ≤ d*N := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*U)
    unfold U at *
    linarith only [he,congrArg (d * ·) hn,mul_le_mul_of_nonneg_left hs h₀.le]
  have hx := cubic hp hd h₀ hN P
  have hb : U*N + volume C e N P ≤ 3*S/2 :=
    by linarith only [hn,show volume C e N P ≤ S from volume_le]
  have hv := hx.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (by unfold N; positivity)
      (sum_nonneg fun _ _ => le_min (by unfold N; positivity) (Nat.cast_nonneg _))) hb 3) (by positivity))
  apply le_of_mul_le_mul_left _ ht
  change _ ≤ S * (16 * (2*C.size+1:ℝ)*U*S^2)
  linarith only [mul_le_mul_of_nonneg_left hv hu.le,congrArg (d^4 * ·) hn]


end QGCT.Quantum.SatBand
