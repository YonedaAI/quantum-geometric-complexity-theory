module

public import QGCT.Contextual.Model

/-!
# An incidence configuration implies a quantitative loss

The result is phrased directly for pools, making it independent of
the particular Boolean implementation of points and hyperplanes.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Module

namespace QGCT.Contextual

variable {n b : ℕ} {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [FiniteDimensional 𝕜 H] {δ : ℝ} {L : ProjectiveLift (BooleanFunction n) 𝕜 H δ}
    {p : SubmodPrice n b}

theorem Realizes.loss (h : Realizes L p) (hd : δ ≤ 1/2)
    (T U : Pool n) (A B : Labels → Pool n) (r c : ℕ)
    (hA : ∀ a, A a ⊆ U) (hB : ∀ b, B b ⊆ U)
    (inc : ∀ a b, sign a b = 1 → A a ⊆ B b)
    (line : ∀ b, b ≠ blank 24 → p.gain T (B b) ≤ 23*r+c)
    (span : ∀ a b, sign a b = -1 → p.gain T U ≤ p.gain T (A a ∪ B b) + c) :
    2*p.gain T U ≤ 47*r + 1000*c := by
  let P := fun a => residual L T U (A a)
  let Q := fun b => residual L T U (B b)
  have hh : 2*(p.gain T U : ℝ) ≤ 47*r + 1000*c := by
    apply incidence_test P Q (fun _ => residual_proj _ _ _ _) (fun _ => residual_proj _ _ _ _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · intro a
      unfold P
      rw [residual_cost L p hd h (hA a)]
      exact sub_le_self _ (Nat.cast_nonneg _)
    · intro b
      unfold Q
      rw [residual_cost L p hd h (hB b)]
      exact sub_le_self _ (Nat.cast_nonneg _)
    · intro b hb
      unfold Q
      rw [residual_cost L p hd h (hB b)]
      exact sub_le_sub_left (by exact_mod_cast line b hb) _
    · exact fun a b hsg => residual_on L hd T (inc a b hsg) (hA a)
    intro a b hsg
    have hs := Set.union_subset (hA a) (hB b)
    refine (residual_off L hd T hs).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    rw [residual_cost L p hd h hs]
    apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact_mod_cast span a b hsg
  exact_mod_cast hh

end QGCT.Contextual
