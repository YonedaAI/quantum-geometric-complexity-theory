module

public import QGCT.Quantum.SatTrailThreshold

/-!
# Simultaneous uncertainty and erasure bounds at every large SAT length
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrail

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

open SatConditional

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

lemma clipped_linear (hp : Projection e) (hg : response C e = parity n)
    (hn : 0 < n) (ha : 2*C.size+1 ≤ b*n)
    (hk : 2*b*(P.card+1)*scale k ≤ n*k^2) :
    n*k^2 ≤ 8*b*(∑ w ∈ signals C \ P, clipped C e k w) := by
  have hh := (after_erasure hp hg k P).trans (Nat.mul_le_mul_right _ ha)
  have hu := Nat.mul_le_mul_left n hk
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith only [hh, hu]

/-- One fixed restriction witnesses both conclusions simultaneously.
The set of good scales is independent of the choice of later tests. -/
theorem sat_trail (hl : 6740 ≤ L) :
    ∃ (n : ℕ) (e : BitString n → BitString L),
      L ≤ 13000*n ∧ Projection e ∧ (∀ x, Table L (e x) = parity n x) ∧
      ∀ C : Circuit signature L 1, ComputesSAT C →
        (∀ k, 3*k ≤ 4*(goodSet C n k).card) ∧
        (∀ k (P : Finset (Pins C)),
          (n*k)^2 ≤ (2*C.size+1) *
            ((P.card+1)*scale k + 4 * ∑ w ∈ signals C \ P, clipped C e k w)) ∧
        (∃ series, Scales C e series ∧ ∀ k,
          (n:ℝ)^2 * (∑ i ∈ range k, 1 / ((scale i:ℝ) * (1 + uncertaintySum C e (series i)))) ≤
            3 * (2*C.size+1)) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection hl
  refine ⟨n,e,hn,hp,he,?_⟩
  intro C hC
  obtain ⟨series,hf⟩ := scales_exist C e
  have hg := hC.response_eq he
  have hd : (n:ℝ) ≤ drift (response C e) := by rw [hg]; exact parity_sensitivity _
  exact ⟨uniform hp hd (Nat.cast_nonneg _),after_erasure hp hg,
    series,hf,hf.harmonic hp hg⟩

/-- If a SAT circuit has linear size, the *sum* of the clipped minimum
formula sizes of distinct shared gates must grow quadratically in the
number of scales, per input bit. Erasures may depend on the circuit. -/
theorem sat_clipped (hl : 6740 ≤ L) :
    ∃ (n : ℕ) (e : BitString n → BitString L),
      L ≤ 13000*n ∧ Projection e ∧ (∀ x, Table L (e x) = parity n x) ∧
      ∀ (C : Circuit signature L 1) (a k : ℕ) (P : Finset (Pins C)),
        ComputesSAT C → C.size ≤ a*L →
        2*((2*a+1)*13000)*(P.card+1)*scale k ≤ n*k^2 →
        L*k^2 ≤ 104000*((2*a+1)*13000)*(∑ w ∈ signals C \ P, clipped C e k w) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection hl
  refine ⟨n,e,hn,hp,he,?_⟩
  intro C a k P hC ha hk
  have hb : 2*C.size+1 ≤ (2*a+1)*13000*n := by
    have hu := Nat.mul_le_mul_left a hn
    linarith only [hu,ha,hn,hl]
  have hv := clipped_linear hp (hC.response_eq he) (by omega) hb hk
  linarith only [hv,Nat.mul_le_mul_right (k^2) hn]


end QGCT.Quantum.SatTrail
