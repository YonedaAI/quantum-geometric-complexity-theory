module

public import QGCT.Pairing.Euler
public import QGCT.Quadrature.Fixed
public import QGCT.Alignment.Costs

/-!
# Local Euler factors give a threshold and an affine reconstruction bound
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Pairing

open Langlands.Arithmetic Alignment
variable {I : Type*} [LinearOrder I] [Fintype I] {o i j : I} {g : I → Bool}

open PowerSeries FiniteField Cslib
open scoped PowerSeries.WithPiTopology

theorem global (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (o : I) (g : I → Bool) (S : Finset I) :
    HasProd (fun P : Place k =>
      (inverseFactor (verifierParameter k p (mismatch o g S) (localFrob k p 2 P)).val
        (degree P))⁻¹)
      (series (Nat.card k) o g S) :=
  verifier_hasProd k p _

theorem affine_bound (q : ℕ) (o : I) (b : ℂ) (c : Finset I → ℂ)
    (hw : (rows o).Nonempty)
    (h : ∀ g : I → Bool, g o = false →
      b + ∑ S ∈ (rows o).powerset, c S * coeff 1 (series q o g S) = (answer g : ℂ)) :
    2 ^ ((rows o).card - 1) ≤ (Quadrature.support (rows o) c).card := by
  refine le_trans (Quadrature.fixed_trace o b (fun S => c S * (q : ℂ)) hw ?_) ?_
  · intro g ho
    simpa only [coefficient, mul_assoc] using h g ho
  · refine card_le_card fun S hs => ?_
    obtain ⟨hs,hne⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hs, left_ne_zero_of_mul hne⟩

local instance (priority := high) labelDec {m : ℕ} : DecidableEq (Label m) :=
  (inferInstance : LinearOrder (Label m)).toDecidableEq

def detected (q : ℕ) (D : Description) : Language Bool :=
  {x | coeff 1 (series q (root _) (guard (D.test x)) (rows (root _))) ≠
    -(q : ℂ) * (rows (root (D.length.eval x.length))).card}

theorem detected_eq {q : ℕ} (hq : q ≠ 0) (D : Description) : detected q D = D.language := by
  ext x
  change coeff 1 _ ≠ _ ↔ _
  rw [threshold hq (guard_empty _), ← Phase.count_pos, label_count, D.mem_iff_count]
end QGCT.Pairing
