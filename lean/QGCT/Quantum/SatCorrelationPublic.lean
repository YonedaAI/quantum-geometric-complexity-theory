module

public import QGCT.Quantum.SatCorrelationPeriod

/-!
# The one-half parity coefficient on actual SAT projections
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open scoped Classical BigOperators ComplexConjugate

variable {n L k m j T : ℕ} {I : Type} {θ : BitString n → I}
    {f g w : BitString n → ℂ}
variable {A Z : Type*} [Fintype A] [Fintype Z]
    {D : Process (BitString n) A Z}
variable {e : BitString n → BitString L} {B : I → BitAlgorithm L Z}

lemma controlled_public (B : I → BitAlgorithm L Z) (θ : BitString n → I) :
    (Process.controlled e θ B).Public θ T :=
  ⟨fun x y h => by simp [Process.controlled,h],fun _ _ x y h => by simp [Process.controlled,h],
    fun x y h => by simp [Process.controlled,h]⟩

lemma controlled_decides {g : BooleanFunction L} (h : Decides e θ B T g (1/3))
    (he : ∀ x, g (e x) = parity n x) : (Process.controlled e θ B).Decides T (parity n) := by
  intro x
  have ht := h x
  rw [he,show (1:ℝ) - 1/3 = 2/3 by norm_num] at ht
  rw [Process.controlled_accept]
  exact ht

/-- A positive answer on the projected subcube forces a single set of at
most 2T raw bits hitting every odd period of the public transcript. -/
theorem controlled_hits (hp : Projection e) {g : BooleanFunction L}
    (he : ∀ x, g (e x) = parity n x) (h : Decides e θ B T g (1/3)) :
    ∃ S : Finset (Fin n), S.card ≤ 2*T ∧ Hits θ S := by
  by_contra! hu
  have h₀ := hidden_of_missed (k:=2*T+1) (fun S hS => hu S (by omega))
  have ht := projection_required hp (controlled_public B θ)
    (fun _ _ => rfl) h₀ (controlled_decides h he)
  omega

theorem controlled_sufficient (hp : Projection e) {g : BooleanFunction L}
    (he : ∀ x, g (e x) = parity n x) (h : Decides e θ B T g (1/3)) (hi : Invariant θ) :
    ∃ S : Finset (Fin n), S.card ≤ 2*T ∧ Sufficient θ S := by
  obtain ⟨S,hS,hh⟩ := controlled_hits hp he h
  exact ⟨S,hS,hh.sufficient hi⟩

lemma sufficient_constant {S : Finset (Fin n)} {c : I}
    (h : Sufficient (fun _ => c) S) : n ≤ S.card := by
  have hu : univ ⊆ S := by
    intro i _
    by_contra hi
    let x : BitString n := fun _ => false
    have he := h (Function.update x i (!(x i))) x rfl (fun j hj =>
      Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _)
    rw [parity_update_not] at he
    simp at he
  simpa using card_le_card hu

theorem parity_projection {g : BooleanFunction L} (hp : Projection e)
    (he : ∀ x, g (e x) = parity n x) {D : BitAlgorithm L Z} (h : D.Computes T g) :
    n ≤ 2*T := by
  have hk : Decides e (fun _ => ()) (fun _ => D) T g (1/3) := by
    intro x
    rw [show (1:ℝ) - 1/3 = 2/3 by norm_num]
    exact h (e x)
  obtain ⟨S,hS,hs⟩ := controlled_sufficient hp he hk (fun _ _ _ _ => rfl)
  exact (sufficient_constant hs).trans hS

/-- An unrestricted workspace, arbitrary common unitaries and any joint
binary measurement are permitted. Every sufficiently large length works. -/
theorem sat_queries [NeZero L] (hl : 6740 ≤ L) : L ≤ 26000 * minimumBitQueries (Table L) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection hl
  obtain ⟨Z,hZ,D,hD⟩ := minimumBitQueries_spec (Table L)
  have h := parity_projection (g:=Table L) hp he hD
  omega

end QGCT.Quantum.SatCorrelation
