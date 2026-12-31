module

public import QGCT.Masking.QueryLocalBounds

/-!
# Every available translate contributes a column

Allow additional rows of arbitrary shape, including padding by a
fixed positive sign, provided all ordinary translates are present.
This comparison uses no parity assumption on the cycle count.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands.Arithmetic
open scoped Classical ComplexOrder

namespace Coherent.PlaceGram

open Witness Fingerprint Leading

variable {n q c t s : ℕ} {ι : Type*} [Fintype ι]
    {R : BooleanFunction n → ι → BooleanFunction n} {D : Data n q}

def Available (R : BooleanFunction n → ι → BooleanFunction n) :=
  ∀ a : BitString n, ∃ i : ι, ∀ f, R f i = translates f a

theorem ordinary_available (n : ℕ) : Available (@translates n) :=
  fun a => ⟨a,fun _ => rfl⟩

theorem padded_available (n : ℕ) : Available (@padded n) :=
  fun a => ⟨some a,fun _ => rfl⟩

def power (n c q : ℕ) : Data n q := fun f U => Recovery.distinct n (2*q) f U ^ c

theorem power_realized (n c q : ℕ) : Realizes (@translates n) c (power n c q) := by
  intro f U
  rw [power,Complex.ofReal_pow]
  exact congrArg (·^c) (translates_walsh f U.val).symm

theorem Available.rank (ha : Available R) (h : Realizes R c D)
    (F : Finset (BooleanFunction n)) :
    (Witness.gram (power n c q) F).rank ≤ (Witness.gram D F).rank := by
  choose i hi using ha
  let j : F × (Fin c → BitString n) → F × (Fin c → ι) := fun fa => (fa.1,i ∘ fa.2)
  have he : columns translates c q F = (columns R c q F).submatrix id j := by
    ext S fa
    simp [columns,j,hi]
  rw [(power_realized _ _ _).rank,he,h.rank]
  exact Matrix.rank_submatrix_le _ _ _
    (ne_top_of_le_ne_top ENat.card_lt_top_of_finite.ne (Matrix.eRank_le_card_width _))

theorem Available.half (ha : Available R) (h : Realizes R c D) (hc : 0 < c) (hn : 0 < n)
    (ht : t ≤ q) (hs : Sparse n s t) :
    #(masks (n-1) t) ≤ (Witness.gram D (Table.circuits n s)).rank := by
  apply le_trans _ (ha.rank h _)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact half_rank (power_realized _ _ _) hc ht hs

end Coherent.PlaceGram

end QGCT.Masking
