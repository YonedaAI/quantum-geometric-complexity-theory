module

public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.OpenBitNetwork
public import Cslib.Computability.Circuit.Full
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Asymptotics.Defs

/-! Statement specification for the separate tensor volume comparison.
No solution file may import this file. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Asymptotics Filter Cslib Cslib.Circuits Cslib.Circuits.Frontier
open Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped Classical

namespace YonedaAI

theorem superlinear_unit :
    ∃ α c : ℝ, 0 < α ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {s : Signature} (I : Interpretation s Bool) (D : Circuit s n 1),
        D.FanInAtMost 2 →
        (∀ bits : Fin n → Bool, ∀ formula : CNF ℕ, List.ofFn bits = encCNF formula →
          (∀ clause ∈ formula, List.length clause = 1) →
            (D.eval I bits 0 = true ↔ formula ∈ SAT)) →
        c * n * (Real.logb 2 n) ^ α < D.size := by
  sorry

theorem superlinear_sat :
    ∃ α c : ℝ, 0 < α ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ D : Circuit (fullSignature 2 Bool) n 1,
        (∀ bits : Fin n → Bool,
          D.eval fullInterpretation bits 0 = true ↔ cnfDecoder.decode (List.ofFn bits) ∈ SAT) →
        c * n * (Real.logb 2 n) ^ α < D.size := by
  sorry

theorem superlinear_network :
    ∃ α c : ℝ, 0 < α ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
        (M : OpenBitNetwork (ZMod 2) (Fin n) V E), M.Trivalent →
        (∀ bits : Fin n → Bool, ∀ formula : CNF ℕ, List.ofFn bits = encCNF formula →
          (∀ clause ∈ formula, List.length clause = 1) →
            M.contraction bits = if formula ∈ SAT then 1 else 0) →
        c * n * (Real.logb 2 n) ^ α < M.size := by
  sorry

theorem unit_error_antichain :
    ∃ α : ℝ, 0 < α ∧ ∀ δ : ℝ, 1/16 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        ∀ {s : Signature} (I : Interpretation s Bool) (D : Circuit s n 1),
          D.FanInAtMost 2 → (D.size : ℝ) ≤ c * n * (Real.logb 2 n)^α →
          ∃ words : (Fin ⌊δ*n⌋₊ → Bool) ↪ (Fin n → Bool),
            (∀ z, ∃ φ : CNF ℕ, List.ofFn (words z) = encCNF φ ∧
              (∀ clause ∈ φ, List.length clause = 1) ∧
                ¬ (D.eval I (words z) 0 = true ↔ φ ∈ SAT)) ∧
            ∀ u v, (∀ k, k ∈ (cnfDecoder.decode (List.ofFn (words u))).vars →
                          k ∈ (cnfDecoder.decode (List.ofFn (words v))).vars) → u = v := by
  sorry

theorem unit_error_rate :
    ∃ α : ℝ, 0 < α ∧ ∀ {s : ℕ → Signature} (I : ∀ n, Interpretation (s n) Bool)
      (D : ∀ n, Circuit (s n) n 1),
      (∀ᶠ n in atTop, (D n).FanInAtMost 2) →
      (fun n => ((D n).size : ℝ)) =o[atTop] (fun n => (n:ℝ) * (Real.logb 2 n)^α) →
      let mistakes := fun n => Finset.univ.filter fun x : Fin n → Bool =>
        (∃ φ : CNF ℕ, List.ofFn x = encCNF φ ∧ ∀ c ∈ φ, List.length c = 1) ∧
          ¬ ((D n).eval (I n) x 0 = true ↔ cnfDecoder.decode (List.ofFn x) ∈ SAT)
      let names := fun n (x : Fin n → Bool) => {k | k ∈ (cnfDecoder.decode (List.ofFn x)).vars}
      let w := fun n => ((mistakes n).powerset.filter fun A =>
        ∀ u ∈ A, ∀ v ∈ A, names n u ⊆ names n v → u = v).sup Finset.card
      Tendsto (fun n => Real.logb 2 (w n) / n) atTop (nhds (1/8)) ∧
      Tendsto (fun n => Real.logb 2 ((mistakes n).image (names n)).card / n) atTop (nhds (1/8)) := by
  sorry

end YonedaAI
