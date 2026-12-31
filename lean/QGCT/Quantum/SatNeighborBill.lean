module

public import QGCT.Quantum.SatNeighborContrast

/-!
# A square-root charge for coherent access to computed signals
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum
open scoped Classical BigOperators

variable {n L : ℕ} {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}
    {P Q : Finset (BitString n)}
variable {I : Type} [Fintype I] {θ : BitString n → I}
    {A Z : Type*} [Fintype A] [Fintype Z]
    {D : Process (BitString n) A Z} {T : ℕ} {δ : ℝ}
    {l : ℕ → A → I → ℕ}
namespace Process

/-- Total formula charge. Each coherent address contributes the square
root of its leaf price on this fiber times twice the Born mass of its
minus component. -/
def bill (D : Process (BitString n) A Z) (θ : BitString n → I)
    (l : ℕ → A → I → ℕ) (t : ℕ) :=
  ∑ u : A × Z, ∑ x, Real.sqrt (l t u.1 (θ x)) * contrast (D.state t x) u ^ 2

def price (D : Process (BitString n) A Z) (θ : BitString n → I)
    (l : ℕ → A → I → ℕ) (t : ℕ) := D.bill θ l t / (2 * 2^n)

/-- For every fixed side-information value the addressed Boolean function
has a formula at the indicated leaf cost. Different times, addresses and
side-information values can use unrelated formulas. -/
def Offers (D : Process (BitString n) A Z) (θ : BitString n → I)
    (l : ℕ → A → I → ℕ) (T : ℕ) :=
  ∀ t < T, ∀ a, Signals θ (fun x => D.oracle t x a) (l t a)

lemma contrast_budget (hw : ∀ x y, 0 ≤ W x y) (hs : ∀ x y, W x y = W y x)
    (hc : ∀ x i, addressIncidence (W x) x id i ≤ 1)
    (he : ∀ x y, W x y ≠ 0 → θ x = θ y)
    (hq : D.Offers θ l T) {t : ℕ} (ht : t < T) :
    total W (fun x y => ∑ u : A × Z, if D.oracle t x u.1 ≠ D.oracle t y u.1
      then contrast (D.state t x) u * contrast (D.state t y) u else 0) ≤
        D.bill θ l t := by
  simp only [total,mul_sum,mul_ite,mul_zero]
  simp_rw [sum_comm (s:=(univ : Finset (BitString n))) (t:=(univ : Finset (A × Z)))]
  exact sum_le_sum fun u _ => weighted_signal hw hs hc he
    (fun x => contrast (D.state t x) u) (hq t ht u.1)

lemma signal_step (hw : ∀ x y, 0 ≤ W x y) (hs : ∀ x y, W x y = W y x)
    (hc : ∀ x i, addressIncidence (W x) x id i ≤ 1)
    (he : ∀ x y, W x y ≠ 0 → θ x = θ y)
    (hq : D.Offers θ l T) {t : ℕ} (ht : t < T)
    (hu : ∀ x y, W x y ≠ 0 → D.layer t x = D.layer t y) :
    D.strain W (t+1) ≤ D.strain W t + 2 * D.bill θ l t := by
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (contrast_budget hw hs hc he hq ht) (by norm_num)) _)
  rw [strain,strain,← total_scale,← total_plus]
  refine total_mono hw fun x y h => ?_
  rw [state,state,hu x y h,← map_sub,LinearIsometryEquiv.norm_map]
  exact contrast_step _ _ _ _

theorem weighted_signals (hw : ∀ x y, 0 ≤ W x y) (hs : ∀ x y, W x y = W y x)
    (hc : ∀ x i, addressIncidence (W x) x id i ≤ 1)
    (he : ∀ x y, W x y ≠ 0 → θ x = θ y) (hq : D.Offers θ l T)
    (hu : ∀ t < T, ∀ x y, W x y ≠ 0 → D.layer t x = D.layer t y) :
    D.strain W T ≤ D.strain W 0 + 2 * ∑ t ∈ range T, D.bill θ l t := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,mul_add,← add_assoc]
    have hk : D.Offers θ l t := fun j hj => hq j (by omega)
    exact (signal_step hw hs hc he hq (Nat.lt_succ_self _) (hu t (by omega))).trans
      (add_le_add_left (ih hk (fun j hj => hu j (by omega))) _)

end Process

end QGCT.Quantum.SatNeighbor
