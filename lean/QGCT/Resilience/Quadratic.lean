module

public import QGCT.Resilience.Axes

/-!
# Examples with r labels requiring (r plus one) squared over four products
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Resilience

open Matrix QGCT.Holography
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
variable {A W I J E : Type*} [Fintype A] [Fintype W] [Fintype I] [Fintype E]

variable [Fintype J] [DecidableEq J] {F : J → I → Bool} {w : Finset J → ℂ}

def support (w : Finset J → ℂ) := univ.filter fun S => w S ≠ 0

omit [Fintype I] in
theorem covered_support (h : Covers F) (hw : Balanced F w) (hm : ∑ S, w S ≠ 0) :
    (support w).card = 2^Fintype.card J := by
  have he : support w = (univ : Finset J).powerset := by
    ext S
    simp [support,every_product h hw hm S]
  rw [he,card_powerset,card_univ]

def half (m : ℕ) : Finset (Fin m ⊕ Fin m) :=
  univ.map Function.Embedding.inl

/-- The obstruction applies even with arbitrary complex weights,
provided the total weight is nonzero. -/
theorem quadratic (m : ℕ) :
    DistinctOn (coordinate (half m)) univ ∧ (axes (half m)).card + 1 = 2^(m+1) ∧
    ∀ w, Balanced (coordinate (half m)) w → ∑ S, w S ≠ 0 →
      4 * (support w).card = ((axes (half m)).card + 1)^2 := by
  have hc : (axes (half m)).card + 1 = 2^(m+1) := by
    rw [axes_card,half,card_map,card_univ,Fintype.card_sum,Fintype.card_fin,
      Nat.add_sub_cancel,pow_succ,mul_two]
  refine ⟨coordinate_distinct _,hc,fun w hw hm => ?_⟩
  rw [covered_support (axes_cover _) hw hm,hc,Fintype.card_sum,Fintype.card_fin,
    pow_succ,pow_add]
  ring
end QGCT.Resilience
