import QGCT.Quantum.SatEntropyErrors
import MatrixExponent.Distinctness

/-!
# Superlinear circuit and tensor network bounds for a fixed SAT language

The proof of tagged-permutation hardness enters here, outside the main library.
The statements use only upstream definitions.
-/

noncomputable section
set_option autoImplicit false

open Asymptotics Filter Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Frontier
open Cslib.Circuits.Boolean.ElementDistinctness Cslib.Encoding Cslib.Complexity
open Cslib.Logic.PL Turing.MultiTapeTM QGCT QGCT.Quantum.SatRoute
open scoped Classical

namespace YonedaAI

theorem superlinear_unit :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ L : ℕ in atTop,
      ∀ {σ : Signature} (B : Interpretation σ Bool) (C : Circuit σ L 1),
        C.FanInAtMost 2 →
        (∀ x : Fin L → Bool, ∀ F : CNF ℕ, List.ofFn x = encCNF F →
          (∀ d ∈ F, List.length d = 1) → (C.eval B x 0 = true ↔ F ∈ SAT)) →
        c * L * (Real.logb 2 L)^a < C.size := by
  obtain ⟨a,ha,h⟩ := transfer (taggedPermutationHard_of_finiteField (ZMod 2))
  refine ⟨a,coefficient a,ha,coefficient_pos a,?_⟩
  filter_upwards [h] with L hL σ B C fan ok
  apply hL B C fan
  rintro x ⟨F,e,u⟩
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, e, Prefix.sat_language]
  change C.eval B x 0 = true ↔ cnfDecoder.decode (encCNF F) ∈ SAT
  rw [cnfDecoder.decode_enc]
  exact ok x F e u

theorem superlinear_sat :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ L : ℕ in atTop,
      ∀ C : Circuit (fullSignature 2 Bool) L 1,
        (∀ x : Fin L → Bool, C.eval fullInterpretation x 0 = true ↔
          cnfDecoder.decode (List.ofFn x) ∈ SAT) →
        c * L * (Real.logb 2 L)^a < C.size := by
  obtain ⟨a,c,ha,hc,h⟩ := superlinear_unit
  refine ⟨a,c,ha,hc,?_⟩
  filter_upwards [h] with L hL C ok
  refine hL fullInterpretation C C.fanInAtMost_fullSignature (fun x F e _ => ?_)
  rw [ok x,e,cnfDecoder.decode_enc]

theorem superlinear_network :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ᶠ L : ℕ in atTop,
      ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E]
        (N : OpenBitNetwork (ZMod 2) (Fin L) V E), N.Trivalent →
        (∀ x : Fin L → Bool, ∀ F : CNF ℕ, List.ofFn x = encCNF F →
          (∀ d ∈ F, List.length d = 1) →
            N.contraction x = if F ∈ SAT then 1 else 0) →
        c * L * (Real.logb 2 L)^a < N.size := by
  obtain ⟨a,ha,h⟩ := network_transfer (taggedPermutationHard_of_finiteField (ZMod 2))
  refine ⟨a,coefficient a,ha,coefficient_pos a,?_⟩
  filter_upwards [h] with L hL V E _ _ _ N tr ok
  apply hL V E N tr
  rintro x ⟨F,e,u⟩
  rw [ok x F e u]
  have iff : Prefix.sat.language.slice L x = true ↔ F ∈ SAT := by
    rw [Language.slice_eq_true_iff,e,Prefix.sat_language]
    change cnfDecoder.decode (encCNF F) ∈ SAT ↔ _
    rw [cnfDecoder.decode_enc]
  simp only [iff]

/-- For each independent prefix there is a different canonical mistake.
Even the sets of occurring variables in these mistakes form an antichain. -/
theorem unit_error_antichain :
    ∃ a : ℝ, 0 < a ∧ ∀ δ : ℝ, 1/16 ≤ δ → δ < 1/8 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℕ in atTop,
        ∀ {σ : Signature} (B : Interpretation σ Bool) (C : Circuit σ L 1),
          C.FanInAtMost 2 → (C.size : ℝ) ≤ c * L * (Real.logb 2 L)^a →
          ∃ e : (Fin ⌊δ*L⌋₊ → Bool) ↪ (Fin L → Bool),
            (∀ u, ∃ F : CNF ℕ, List.ofFn (e u) = encCNF F ∧
              (∀ d ∈ F, List.length d = 1) ∧ ¬ (C.eval B (e u) 0 = true ↔ F ∈ SAT)) ∧
            ∀ u v, (∀ i, i ∈ (cnfDecoder.decode (List.ofFn (e u))).vars →
                          i ∈ (cnfDecoder.decode (List.ofFn (e v))).vars) → u = v := by
  obtain ⟨a,ha,h⟩ := Quantum.SatRobust.robust (taggedPermutationHard_of_finiteField (ZMod 2))
  refine ⟨a,ha,fun δ lo hi => ?_⟩
  obtain ⟨c,hc,H⟩ := h δ lo hi
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with L hL σ B C hf hs
  obtain ⟨e,hw,he⟩ := (hL B C hf hs).1
  refine ⟨e,fun u => ?_,fun u v hsub => he u v (fun {i} hi => hsub i hi)⟩
  obtain ⟨⟨F,hf,hu⟩,hne⟩ := (Finset.mem_filter.mp (hw u).1).2
  refine ⟨F,hf,hu,fun h => hne ?_⟩
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, hf, Prefix.sat_language]
  change C.eval B (e u) 0 = true ↔ cnfDecoder.decode (encCNF F) ∈ SAT
  rw [cnfDecoder.decode_enc]
  exact h

theorem unit_error_rate :
    ∃ a : ℝ, 0 < a ∧ ∀ {sig : ℕ → Signature} (B : ∀ L, Interpretation (sig L) Bool)
      (C : ∀ L, Circuit (sig L) L 1),
      (∀ᶠ L in atTop, (C L).FanInAtMost 2) →
      (fun L => ((C L).size : ℝ)) =o[atTop] (fun L => (L:ℝ) * (Real.logb 2 L)^a) →
      let bad := fun L => Finset.univ.filter fun x : Fin L → Bool =>
        (∃ F : CNF ℕ, List.ofFn x = encCNF F ∧ ∀ d ∈ F, List.length d = 1) ∧
          ¬ ((C L).eval (B L) x 0 = true ↔ cnfDecoder.decode (List.ofFn x) ∈ SAT)
      let vars := fun L (x : Fin L → Bool) => {i | i ∈ (cnfDecoder.decode (List.ofFn x)).vars}
      let width := fun L => ((bad L).powerset.filter fun U =>
        ∀ x ∈ U, ∀ y ∈ U, vars L x ⊆ vars L y → x = y).sup Finset.card
      Tendsto (fun L => Real.logb 2 (width L) / L) atTop (nhds (1/8)) ∧
      Tendsto (fun L => Real.logb 2 ((bad L).image (vars L)).card / L) atTop (nhds (1/8)) := by
  obtain ⟨a,ha,h⟩ := Quantum.SatEntropy.error_rates
    (taggedPermutationHard_of_finiteField (ZMod 2))
  refine ⟨a,ha,?_⟩
  intro σ B C hf hs bad vars width
  have he : bad = fun L => Quantum.SatRobust.wrong (C L) (B L) := by
    funext L
    ext x
    simp only [bad,Quantum.SatRobust.wrong,Finset.mem_filter,Finset.mem_univ,true_and]
    refine and_congr Iff.rfl (not_congr ?_)
    symm
    rw [Bool.eq_iff_iff,Language.slice_eq_true_iff,Prefix.sat_language]
    rfl
  have hw : width = fun L => Quantum.SatEntropy.errorWidth (C L) (B L) := by
    funext L
    unfold width Quantum.SatEntropy.errorWidth
    rw [he]
    apply congrArg (fun W : Finset (Finset (Fin L → Bool)) => W.sup Finset.card)
    ext U
    simp only [Finset.mem_filter]
    rfl
  rw [hw,he]
  exact h B C hf hs

end YonedaAI

#print axioms YonedaAI.superlinear_unit
#print axioms YonedaAI.superlinear_sat
#print axioms YonedaAI.superlinear_network
#print axioms YonedaAI.unit_error_antichain
#print axioms YonedaAI.unit_error_rate
