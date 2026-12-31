module

public import QGCT.Quantum.SatTrailClipping

/-!
# A clipped formula-size bound for genuine shared gates after any erasures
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

variable {series : ℕ → BitString n → Finset (Pins C)}

lemma demand_saturated (C : Circuit signature L 1) (e : BitString n → BitString L)
    (series : ℕ → BitString n → Finset (Pins C))
    (k : ℕ) (w : Pins C) : demand C e series k w ^ 2 ≤ (scale k:ℝ) := by
  rw [scale_cast]
  exact pow_le_pow_left₀ demand_nonneg demand_le 2

lemma drop (C : Circuit signature L 1) (e : BitString n → BitString L)
    (series : ℕ → BitString n → Finset (Pins C))
    (k : ℕ) (P : Finset (Pins C)) :
    (∑ w ∈ signals C, demand C e series k w ^ 2) ≤
      P.card * (scale k:ℝ) + ∑ w ∈ signals C \ P, demand C e series k w ^ 2 := by
  have hs : signals C ⊆ P ∪ (signals C \ P) := by
    intro w hw
    by_cases h : w ∈ P
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hw,h⟩)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  have hd : Disjoint P (signals C \ P) :=
    disjoint_left.mpr fun _ hw he => (mem_sdiff.mp he).2 hw
  rw [sum_union hd]
  have hm := sum_le_sum (s:=P) fun w _ => demand_saturated C e series k w
  rw [sum_const,nsmul_eq_mul] at hm
  exact add_le_add_left hm _

/-- An erased set can contain the largest or most reused signals.
Every surviving shared gate is counted once, at a clipped price. -/
theorem after_erasure (hp : Projection e) (hg : response C e = parity n)
    (k : ℕ) (P : Finset (Pins C)) :
    (n*k)^2 ≤ (2*C.size+1) *
      ((P.card+1)*scale k + 4 * ∑ w ∈ signals C \ P, clipped C e k w) := by
  obtain ⟨series,hf⟩ := scales_exist C e
  have h := hf.density hp hg k
  have hu := (drop C e series k P).trans (add_le_add_right
    (sum_le_sum (s:=signals C \ P) fun w _ => hf.clipped_bound hp k w) _)
  rw [← mul_sum] at hu
  have hh : ((n:ℝ)*k)^2 ≤ (2*C.size+1) *
      (((P.card:ℝ)+1)*scale k + 4 * ∑ w ∈ signals C \ P, (clipped C e k w:ℝ)) := by
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hu]) (by positivity))
  exact_mod_cast hh


end QGCT.Quantum.SatTrail
