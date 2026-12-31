module

public import QGCT.Masking.NoiseEnergy

/-!
# Noise in individual entries of the complete sign tensors

Use normalized moments. The total variation discrepancy on every
sample of at most d points is at most 2^(n−1) times the squared
maximum entry discrepancy through order d. Conversely any entry
discrepancy is at most twice the total variation bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Rigidity

namespace Noise

variable {n m k d r B : ℕ} {f g : BooleanFunction n} {ε : ℝ}

def EntryClose (f g : BooleanFunction n) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ ℓ ≤ d, ∀ xs : Fin ℓ → BitString n, |moment f xs - moment g xs| / 2^n ≤ ε

theorem bias_moment (f g : BooleanFunction n) (S : Finset (BitString n))
    (y : BitString n → Bool) :
    ∃ ℓ ≤ #S, ∃ xs : Fin ℓ → BitString n,
      (bias (translates f) (translates g) S y : ℝ) = moment f xs - moment g xs := by
  let A := S.filter fun x => y x
  let xs := fun i => (A.equivFin.symm i).val
  refine ⟨#A,card_filter_le _ _,xs,?_⟩
  have hh (u : BooleanFunction n) :
      ∑ i, ∏ x ∈ A, zs (translates u i x) = zmoment u xs := by
    apply sum_congr rfl
    intro i _
    rw [← prod_coe_sort]
    apply Fintype.prod_equiv A.equivFin
    intro x
    simp only [xs,Equiv.symm_apply_apply,translates]
  rw [bias_eq]
  change (((∑ i, ∏ x ∈ A, zs (translates f i x)) -
    (∑ i, ∏ x ∈ A, zs (translates g i x)) : ℤ) : ℝ) = _
  rw [hh,hh,Int.cast_sub,zmoment_cast,zmoment_cast]

theorem EntryClose.tvClose (h : EntryClose f g d ε) :
    TVClose f g d ((ε * 2^n)^2 / (2 * 2^n)) := by
  intro S hs
  rw [tv,div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < 2*2^n)]
  let M := Fintype.card (BitString n)
  have he := Int.cast_le (R := ℝ) |>.mpr (variation_energy (translates f) (translates g) S)
  push_cast at he
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^M)
  apply he.trans
  have hh (y : BitString n → Bool) :
      (bias (translates f) (translates g) S y : ℝ)^2 ≤ (ε * 2^n)^2 := by
    obtain ⟨ℓ,hℓ,xs,heq⟩ := bias_moment f g S y
    rw [heq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mp
      (h _ (hℓ.trans hs) xs)) _
  refine (sum_le_sum fun y _ => hh y).trans ?_
  simp [M]

theorem EntryClose.bounded (h : EntryClose f g d ε) (he : (ε * 2^n)^2 ≤ r) :
    Bounded (translates f) (translates g) d r := by
  apply tvClose_iff.mp
  exact fun S hs => (h.tvClose S hs).trans (div_le_div_of_nonneg_right he (by positivity))

theorem EntryClose.transfer (h : EntryClose f g d ε) (he : (ε * 2^n)^2 ≤ r)
    (hr : r < 2 * 2^n) (hc : r + 1 + 2*k ≤ d) (hk : 0 < k)
    (hb : 0 < B) (hB : 2^n ≤ B^(2*k)) :
    size f ≤ reconstruction n B (size g) ∧
      batchSize f ≤ reconstruction n B (batchSize g) :=
  (tvClose_iff.mpr (h.bounded he)).transfer hr hc hk hb hB

theorem entry_le_variation (f g : BooleanFunction n) (xs : Fin m → BitString n) :
    |moment f xs - moment g xs| ≤
      (variation (translates f) (translates g) (univ.image xs) : ℝ) := by
  let p := fun u : BitString n → Bool => ∏ i, zs (u (xs i))
  have hp (u) : |p u| ≤ 1 := by
    have hh (b : Bool) : |zs b| = 1 := by cases b <;> decide
    simp [p,abs_prod,hh]
  have hh := difference_le (translates f) (translates g) (univ.image xs) p hp
  have hm (i) : xs i ∈ univ.image xs := mem_image_of_mem _ (mem_univ i)
  simp only [p,sample,clip_apply _ (hm _),translates] at hh
  change |zmoment f xs - zmoment g xs| ≤ _ at hh
  rw [← zmoment_cast,← zmoment_cast,← Int.cast_sub,← Int.cast_abs]
  exact_mod_cast hh

theorem TVClose.entries (h : TVClose f g d ε) : EntryClose f g d (2*ε) := by
  intro ℓ hℓ xs
  have hh := h (univ.image xs) (card_image_le.trans (by simpa using hℓ))
  rw [tv,div_le_iff₀ (by positivity : (0:ℝ) < 2*2^n)] at hh
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^n)]
  exact (entry_le_variation f g xs).trans (hh.trans (by apply le_of_eq;ring))

end Noise

end QGCT.Masking
