module

public import QGCT.Quantum.SatBandWeight

/-!
# A demand law for true conditional formula costs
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

lemma dual {v : ℝ} (hv : 0 ≤ v) (hf : Schedule C e R t univ F) (hp : Projection e)
    (ht : 1 ≤ t) (hd : d ≤ drift (response C e)) :
    2*v*d ≤ average C e F + v^2 + ledger C e (ones n) univ F v / energy (ones n) univ := by
  obtain ⟨W,hw,ho,hm⟩ := sensitivity_witness C e
  have he := unit_pos n
  have hx := (mul_le_mul_of_nonneg_right hd he.le).trans hm
  have hu := (mul_le_mul_of_nonneg_left hx
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hv)).trans (accumulate hv hf hp ht hw ho)
  rw [average,div_add' _ _ _ he.ne',← add_div,le_div_iff₀ he]
  linarith only [hu]


theorem rescaled (hf : Schedule C e (signals C) (threshold Z) univ F) (hp : Projection e)
    (hZ : 1 ≤ Z) (hN : 0 ≤ N) (hd : d ≤ drift (response C e)) :
    4*N*d*Z + threshold Z * depth C F * Z^2 ≤
      (2*C.size+1:ℝ)*Z^4 + 4*N * (N + moving C e F Z N) := by
  have ht := threshold_pos hZ
  have hz := zero_lt_one.trans_le hZ
  have hx := mul_le_mul_of_nonneg_left
    (dual (by positivity : 0 ≤ 2*N/Z) hf hp ht hd) (sq_nonneg Z)
  rw [mul_add,mul_add,show Z^2 * (2 * (2*N/Z) * d) = 4*N*d*Z by field_simp;ring,
    show Z^2 * (2*N/Z)^2 = 4*N^2 by field_simp;ring] at hx
  have ha : (cap C e univ (threshold Z):ℝ) ≤ (2*C.size+1:ℝ) * threshold Z := by
    exact_mod_cast cap_bound C e univ ht
  have hb := (hf.average_shared hp ht).trans (ha.trans
    (mul_le_mul_of_nonneg_left (threshold_le Z) (by positivity)))
  linarith only [hx,ledger_bound hf hz hN,mul_le_mul_of_nonneg_left hb (sq_nonneg Z)]

theorem demand (hf : Schedule C e (signals C) (threshold Z) univ F) (hp : Projection e)
    (hc : Calibrated C d N Z) (hN : 0 < N) (hd : d ≤ drift (response C e)) :
    3*d*Z ≤ 4*(N + moving C e F Z N) := by
  have hx := rescaled hf hp hc.1 hN.le hd
  have hh := mul_nonneg (mul_nonneg (Nat.cast_nonneg (threshold Z))
    (depth_nonneg (C:=C) (F:=F))) (sq_nonneg Z)
  apply le_of_mul_le_mul_left _ hN
  linarith only [hx,hh,congrArg (Z * ·) hc.2]

theorem cube {x : ℝ} (hc : Calibrated C d N Z) (hd : 0 ≤ d) (h : 3*d*Z ≤ 4*x) :
    27 * d^4 * N ≤ 64 * (2*C.size+1:ℝ) * x^3 := by
  have hz := zero_le_one.trans hc.1
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3)
    (by positivity : 0 ≤ (2*C.size+1:ℝ))
  linarith only [hh,congrArg (d^3 * ·) hc.2]


end QGCT.Quantum.SatBand
