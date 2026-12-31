module

public import QGCT.Centered.Programs
public import QGCT.Centered.Transfer
public import QGCT.Transfer.Circuits

/-!
# One explicit arithmetic rank problem at each input width
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean
variable {m : ℕ}

/-- A cap determined by the size of the input alphabet, independent of
the function or of any optimal-price data. -/
def depth (m : ℕ) := Nat.clog 2 (QGCT.budget m (2^m))

theorem truth_bound (f : BooleanFunction m) :
    complexity interpretation (single f) ≤ 2^depth m := by
  let X := ((truth f)ᶜ).toFinset
  obtain ⟨g,hg,hc⟩ := cofinite_circuit X
  have he : g = f := by
    have ht : truth g = truth f := by simpa [X] using hg
    funext x
    have h : g x = true ↔ f x = true := Set.ext_iff.mp ht x
    exact Bool.eq_iff_iff.mpr h
  have hl : X.card ≤ 2^m := by
    simpa [BitString] using card_le_univ X
  rw [← he]
  exact (hc.trans (budget_mono m hl)).trans (Nat.le_pow_clog (by decide : 1 < 2) _)

theorem program_exact (f : BooleanFunction m) :
    programRank (depth m) {f} =
      fixedCost m (depth m) + complexity interpretation (single f) := by
  rw [single_rank,min_eq_left (truth_bound f)]

/-- An explicit family for all languages. -/
def excess (L : Language Bool) (n : ℕ) :=
  programRank (depth n) {L.slice n} - fixedCost n (depth n)

theorem excess_eq (L : Language Bool) (n : ℕ) :
    excess L n = complexity interpretation (single (L.slice n)) := by
  rw [excess,program_exact,Nat.add_sub_cancel_left]

theorem polynomial_catalog (L : Language Bool) :
    L ∈ PPolyOn encBits ↔ PolynomiallyBounded (excess L) := by
  rw [mem_PPolyOn_encBits_iff, mem_PPoly,show excess L =
    (fun n => complexity interpretation (single (L.slice n))) from funext (excess_eq L)]

def ExplicitGap (q : ℕ) := ∃ d : Description,
  ¬ PolynomiallyBounded (excess (Pairing.detected q d))

theorem explicit_transfer (q : ℕ) (hq : q ≠ 0) : YonedaAI.StrongerGoal ↔ ExplicitGap q := by
  rw [YonedaAI.detector_price q hq]
  constructor
  · rintro ⟨d,p,hp⟩
    exact ⟨d,fun h => hp (price_polynomial_of_PPoly ((polynomial_catalog _).mpr h) p)⟩
  · rintro ⟨d,hd⟩
    refine ⟨d,optimalPrice,?_⟩
    have he : excess (Pairing.detected q d) = slicePrice optimalPrice (Pairing.detected q d) :=
      funext fun n => (excess_eq _ _).trans (optimalPrice_singleton _).symm
    rwa [← he]

theorem program_sufficient {q : ℕ} (hq : q ≠ 0) (h : ExplicitGap q) :
    YonedaAI.UniformGoal :=
  YonedaAI.sufficient (YonedaAI.nonuniform_contract.mp ((explicit_transfer q hq).mpr h))
end QGCT.Centered
