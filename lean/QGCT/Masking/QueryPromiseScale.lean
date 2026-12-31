module

public import QGCT.Masking.QueryPromiseLower

/-!
# At the resolving order the promise and full certification costs diverge

The same sparse target works for a whole budget class, a bounded-error
promise separation, and the one-sided certificate obstruction.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Batch QGCT.Voting Noise Filter

namespace Coherent.Binary

variable {n m t s B : ℕ} {u : BooleanFunction n} {z : Fin m → BitString n}
    {E : Experiment n t}

def Sandwich (B : ℕ) (u : BooleanFunction n) (z : Fin m → BitString n) (t : ℕ) : Prop :=
  (∃ q : ℕ, q^2 * B^2 ≤ 1024*t^2*2^n ∧ ∃ A : Experiment n q,
      Promise u (labelled u z) t A) ∧
  (∀ q (A : Experiment n q), Promise u (labelled u z) t A → 3*2^n ≤ 16*q^2*m)

theorem Joint.sandwich (h : Joint B u z (Cheap s) E) (hs : 1 ≤ s) (hm : 0 < m)
    (ht : 0 < t) (hb : 0 < B) (hu : ∀ x ∉ univ.image z, u x = false) :
    Sandwich B u z t :=
  ⟨promise_upper h.bounded hm ht hb,fun _ _ => promise_lower hu (h.below _ (empty_cheap hs))⟩

theorem polynomial_promise {s : ℕ → ℕ} (hs : PolynomiallyBounded s)
    (hl : ∀ᶠ n in atTop, 6*(n+1) ≤ s n) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n in atTop, ∃ (u : BooleanFunction n) (z : Fin (length n (s n)) → BitString n)
      (E : Experiment n (halfOrder n)),
      (∀ x ∉ univ.image z, u x = false) ∧ size u ≤ length n (s n) * (2*n+2) + 6 ∧
      (s n:ℝ) < maximumPrice {u} ∧ Joint (n+2) u z (Cheap (s n)) E ∧
      CostlyLow (labelled u z) (halfOrder n) k ∧ Sandwich (n+2) u z (halfOrder n) := by
  filter_upwards [(polynomial_sparse hs hl hk).2,hl] with n hn hns
  obtain ⟨u,z,E,hu,hc,hp,he,ho⟩ := hn
  exact ⟨u,z,E,hu,hc,hp,he,ho,he.sandwich (by omega) (length_positive _ _) (resolves n).pos
    (by omega) hu⟩

end Coherent.Binary

end QGCT.Masking
