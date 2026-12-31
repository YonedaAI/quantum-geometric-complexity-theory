module

public import QGCT.Quantum.SatRouteScale
public import Cslib.Computability.Circuit.Full
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Circuit.InnerSize
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Circuit and network bounds for the pinned SAT table from tagged-permutation hardness

The external volume bound is a hypothesis in every asymptotic result.
The local transfer uses the Frontier compiler and the selector argument
of Zhou, arXiv:2611.38525v3, Theorem 7.22, with the actual CSLib encoding.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ElementDistinctness
open Cslib.Circuits.Frontier Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped Classical

namespace QGCT.Quantum.SatRoute

variable {h n b L : ℕ} {I : Type}

variable {R : Type} [CommRing R]

/-- Uniformity in the basis, interpretation and the circuit chosen
at each length. The only source lower bound is TaggedPermutationHard. -/
theorem transfer (hard : TaggedPermutationHard R) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℕ in atTop,
      ∀ {σ : Signature} (B : Interpretation σ Bool) (C : Circuit σ L 1),
        C.FanInAtMost 2 → UnitCircuit C B →
          coefficient a * L * (Real.logb 2 L)^a < C.size := by
  obtain ⟨a,ha,hh⟩ := hard
  have hp : ∀ᶠ h : ℕ in atTop, 512 < (h:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 512)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hh.and hp)
  refine ⟨a,ha,?_⟩
  filter_upwards [scale t] with L hs σ B C hf hc
  obtain ⟨h,hi,h₈,hL,hl⟩ := hs
  obtain ⟨V,E,vT,eT,dE,M,hM,hv,he⟩ := compiled hf hc hL R
  have hn := (ht h hi).1 V E M hM he
  exact conversion ha h₈ (ht h hi).2 hL hl (hn.trans (Nat.cast_le.mpr hv))

/-- Every fixed linear budget is eventually exceeded, including for
circuits with arbitrary binary truth tables at unrestricted depth. -/
theorem beyond_linear (hard : TaggedPermutationHard R) (d : ℝ) :
    ∀ᶠ L : ℕ in atTop,
      ∀ {σ : Signature} (B : Interpretation σ Bool) (C : Circuit σ L 1),
        C.FanInAtMost 2 → UnitCircuit C B → d * L < C.size := by
  obtain ⟨a,ha,hh⟩ := transfer hard
  have ht : ∀ᶠ L : ℕ in atTop, d / coefficient a ≤ (Real.logb 2 L)^a :=
    ((tendsto_rpow_atTop ha).comp ((Real.tendsto_logb_atTop
      (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop)).eventually
        (eventually_ge_atTop _)
  filter_upwards [hh,ht] with L h₁ h₂ σ B C hf hc
  refine lt_of_le_of_lt ?_ (h₁ B C hf hc)
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (coefficient_pos a)).mp h₂)
    (Nat.cast_nonneg (α:=ℝ) L)]

theorem sat_full (hard : TaggedPermutationHard (ZMod 2)) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ L : ℕ in atTop,
      ∀ C : Circuit (fullSignature 2 Bool) L 1,
        C.Computes fullInterpretation (single (Prefix.sat.language.slice L)) →
          c * L * (Real.logb 2 L)^a < C.size := by
  obtain ⟨a,ha,h⟩ := transfer hard
  refine ⟨a,_,ha,coefficient_pos a,?_⟩
  filter_upwards [h] with L hL C hc
  exact hL _ C C.fanInAtMost_fullSignature (fun x _ => congrFun (hc x) 0)

/-- Natural-number minima in the full binary basis on the unit
promise, and in the repository's De Morgan basis on all words. -/
theorem sat_complexity (hard : TaggedPermutationHard (ZMod 2)) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ L : ℕ in atTop,
      let f := single (Prefix.sat.language.slice L)
      c * L * (Real.logb 2 L)^a <
        complexityOn (fullInterpretation (k:=2)) {x | Valid x} f ∧
      c * L * (Real.logb 2 L)^a < complexity interpretation f := by
  obtain ⟨a,ha,h⟩ := transfer hard
  refine ⟨a,_,ha,coefficient_pos a,?_⟩
  filter_upwards [h] with L hL
  let f := single (Prefix.sat.language.slice L)
  obtain ⟨C,hc,hs⟩ := exists_computesOn_size_eq_complexityOn
    (I:=fullInterpretation (k:=2)) (S:={x | Valid x}) (f:=f)
  obtain ⟨D,hd,hd'⟩ := exists_computes_size_eq_complexity (I:=interpretation) (f:=f)
  constructor
  · rw [← hs]
    exact hL _ C C.fanInAtMost_fullSignature (fun x hx => congrFun (hc hx) 0)
  rw [← hd']
  exact hL _ D D.fanInAtMost_two (fun x _ => congrFun (hd x) 0)

/-- The bound also holds directly for exact trivalent tensor
networks on unit CNFs over the very same ring, measured in vertices
and exterior wires by the Frontier size function. -/
theorem network_transfer (hard : TaggedPermutationHard R) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℕ in atTop,
      ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
        (N : OpenBitNetwork R (Fin L) V E), N.Trivalent → UnitTable N →
          coefficient a * L * (Real.logb 2 L)^a < N.size := by
  obtain ⟨a,ha,hh⟩ := hard
  have hp : ∀ᶠ h : ℕ in atTop, 512 < (h:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 512)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hh.and hp)
  refine ⟨a,ha,?_⟩
  filter_upwards [scale t] with L hs V E _ _ _ N hf hc
  obtain ⟨h,hi,h₈,hL,hl⟩ := hs
  obtain ⟨M,_,hM,hv,he⟩ := restrict_tagged hf hc hL
  have hn := (ht h hi).1 V E M hM he
  have hw := hf.volume_le_three_mul_size
  exact conversion ha h₈ (ht h hi).2 hL hl (hn.trans (Nat.cast_le.mpr (by omega)))

end QGCT.Quantum.SatRoute
