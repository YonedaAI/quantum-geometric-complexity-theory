module

public import QGCT.Alignment.Unique
public import QGCT.Langlands.ArithmeticSinglePlace

/-!
# One alignment controls Born mass, bond cost and Frobenius factors
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Alignment

open Cslib
variable {I : Type*} [LinearOrder I] {o i j : I} {g : I → Bool}

open Matrix FiniteField PowerSeries GeometricComplexity TensorPricing
open Langlands Langlands.Arithmetic
open scoped PowerSeries.WithPiTopology
variable [Fintype I] {K : Type*} [Field K]
variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {e : ℕ} [NeZero e] {G : Subgroup (Gal(Extension F p e / F))}
    [Fintype (Gal(Extension F p e / F) ⧸ G)] [DecidableEq (Gal(Extension F p e / F) ⧸ G)]
    (h : 2 ∣ Nat.card G) (u : CosetSection G)

omit [LinearOrder I] in
theorem not_full (ho : g o = false) : Phase.count g < Fintype.card I := by
  unfold Phase.count Quantum.accepting
  exact card_lt_card (show univ.filter (fun j => g j = true) ⊂ univ from
    ⟨filter_subset _ _, fun he => by
      have hx := (mem_filter.mp (he (mem_univ o))).2
      simp [ho] at hx⟩)

theorem local_identity (ho : g o = false) (Q : Place F)
    (hq : Odd (degree Q / Nat.gcd G.index (degree Q))) :
    probeFactor h u g Q = probeFactor h u (fun _ : I => false) Q ↔ Phase.count g = 0 := by
  have hy : Phase.count (fun _ : I => false) = 0 := by simp [Phase.count, Quantum.accepting]
  rw [probeFactor_eq_iff,hy,add_zero]
  simp [Nat.not_even_iff_odd.mpr hq, (not_full ho).ne]

theorem structural {E : Type*} [PseudoMetricSpace E] (x y : E)
    (Q : Place F) (hq : Odd (degree Q / Nat.gcd G.index (degree Q)))
    (ho : g o = false) {U : GL I K} (hu : Aligns K o g U) :
    let r := (1 - U.val).rank
    r = Phase.count g ∧
    (table K (reference o g) - table K (source o g)).rank = r ∧
    (Fintype.card I : ℝ) * Phase.born g = r ∧
    twoSitePrice x y (Phase.pointed g) = dist x y * bits (r+1) ∧
    coeff 1 (∏' P : Place F, (probeFactor h u g P)⁻¹) =
      (Nat.card F : ℂ) * ((Fintype.card I : ℂ) - 2 * r) ∧
    (probeFactor h u g Q = probeFactor h u (fun _ : I => false) Q ↔ r = 0) ∧
    (shuffle ho o ≠ o ↔ 0 < r) := by
  let _ : Nonempty I := ⟨o⟩
  dsimp only
  rw [align_rank K ho hu,table_rank K ho,Phase.born_mass,Phase.price_eq,
    probe_euler_product,coeff_one_probeL,Phase.trace_eq,local_identity h u ho Q hq,
    decision ho,Phase.count_pos]
  simp
end QGCT.Alignment
