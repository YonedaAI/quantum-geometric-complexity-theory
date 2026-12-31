module

public import QGCT.Gap.RowsParityEstimate
public import QGCT.Gap.RowsTransfer

/-!
# A uniform finite-batch lower bound for directed Hamiltonicity

At every odd batch size the last copy increases the certified
cost by one eighth of the matrix size above the uniform rate.
This compares lower bounds. It makes no assertion that either
one is the optimal price.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Rows

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton Tour
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {B : Finset (Fin m)} {z : Fin k → Fin m} {x : BitString (m*m)}
variable {q d b : ℕ} {r L : ℝ} {J : Finset (Fin k)}
variable {N : ℕ}

open Filter Branch

theorem parity_quantitative {a : ℕ} (ha : 576 ≤ a) (hm : a^3 ≤ m) (N : ℕ) :
    Fund (directedHamiltonian m) N (((11/8-1/(a:ℝ))*N+(↑(N%2:ℕ):ℝ)/8)*(m:ℝ)^2) := by
  obtain ⟨k,q,hk,hl,h₁,h₂⟩ := common ha hm
  apply (funded hk hl N).mono
  apply le_trans _ (total_parity hk N m q)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)))
  have he : (N:ℝ) = (↑(2*(N/2):ℕ):ℝ) + (↑(N%2:ℕ):ℝ) := by
    exact_mod_cast (show N = 2*(N/2)+N%2 by omega)
  conv_lhs => rw [he]
  exact le_of_eq (by ring)

theorem parity_eventual (hr : r < 11/8) :
    ∀ᶠ m : ℕ in atTop, ∀ N : ℕ,
      Fund (directedHamiltonian m) N ((r*N+(↑(N%2:ℕ):ℝ)/8)*(m:ℝ)^2) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (max (576:ℝ) (1/(11/8-r)))
  have hp : 576 ≤ a := by exact_mod_cast (le_max_left _ _).trans ha.le
  have hq : 1/(11/8-r) ≤ (a:ℝ) := (le_max_right _ _).trans ha.le
  have hs : 1/(a:ℝ) ≤ 11/8-r := by
    rwa [div_le_iff₀ (by positivity : (0:ℝ) < a),mul_comm,← div_le_iff₀ (sub_pos.mpr hr)]
  filter_upwards [eventually_ge_atTop (a^3)] with m hm N
  apply (parity_quantitative hp hm N).mono
  exact mul_le_mul_of_nonneg_right (add_le_add_left
    (mul_le_mul_of_nonneg_right (by linarith only [hs]) (Nat.cast_nonneg N)) _) (sq_nonneg _)

theorem parity_restored (hr : r < 11/8) :
    ∀ᶠ m : ℕ in atTop, ∀ (N : ℕ) (Z : Multiset (Pool (m*m))) (c : ℕ),
      Run (binRules (m*m)) (Z + N • {∅}) (Z + N • {{directedHamiltonian m}}) c →
      (r*N+(↑(N%2:ℕ):ℝ)/8)*(m:ℝ)^2 ≤ c := by
  filter_upwards [parity_eventual hr] with m hm
  exact fun N _ _ h => (hm N).restored h

theorem parity_reserve (hr : r < 11/8) :
    ∀ᶠ m : ℕ in atTop, ∀ N R : ℕ,
      (r*N+(↑(N%2:ℕ):ℝ)/8)*(m:ℝ)^2 ≤ reserveCost {directedHamiltonian m} R N := by
  filter_upwards [parity_eventual hr] with m hm
  exact fun N R => (hm N).reserve R

end QGCT.Gap.Slices.Cut.Rows
