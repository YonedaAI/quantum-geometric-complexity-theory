module

public import QGCT.Masking.NoiseLog

/-!
# Robust comparison from a single even tensor

Normalize each translated row by xoring with its value at the origin.
The odd products in these new tables require one extra slot in the
original tensor, which always fits. Even products are unchanged.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Rigidity

namespace Noise

variable {n m r k L B t : ℕ} {f g : BooleanFunction n} {ε : ℝ}

def EvenClose (f g : BooleanFunction n) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ xs : Fin (2*t) → BitString n, |moment f xs - moment g xs| / 2^n ≤ ε

theorem EvenClose.symm (h : EvenClose f g t ε) : EvenClose g f t ε := by
  intro xs
  rw [abs_sub_comm]
  exact h xs

theorem EvenClose.lower (h : EvenClose f g t ε) (hm : m ≤ 2*t) (he : Even m)
    (xs : Fin m → BitString n) :
    |((zmoment f xs - zmoment g xs : ℤ) : ℝ)| ≤ ε * 2^n := by
  have hh (ℓ : ℕ) (hℓ : ℓ = 2*t) (ys : Fin ℓ → BitString n) :
      |((zmoment f ys - zmoment g ys : ℤ) : ℝ)| ≤ ε * 2^n := by
    subst ℓ
    rw [Int.cast_sub,zmoment_cast,zmoment_cast]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mp (h ys)
  obtain ⟨a,ha⟩ := he
  rw [← zmoment_extend f xs (t-a),← zmoment_extend g xs (t-a)]
  exact hh _ (by omega) _

def relative (f : BooleanFunction n) (a x : BitString n) : Bool :=
  f (shift a (origin n)) ^^ f (shift a x)

def relativeSum (f : BooleanFunction n) (xs : Fin m → BitString n) : ℤ :=
  ∑ a, ∏ i, zs (relative f a (xs i))

theorem relative_even (f : BooleanFunction n) (xs : Fin m → BitString n) (he : Even m) :
    relativeSum f xs = zmoment f xs := by
  obtain ⟨r,hr⟩ := even_iff_exists_two_mul.mp he
  simp [relativeSum,relative,zs_xor,prod_mul_distrib,hr,pow_mul,zmoment]

theorem relative_odd (f : BooleanFunction n) (xs : Fin m → BitString n) (he : Odd m) :
    relativeSum f xs = zmoment f (Fin.cons (origin n) xs) := by
  obtain ⟨r,hr⟩ := he
  simp [relativeSum,relative,zs_xor,prod_mul_distrib,hr,pow_succ,pow_mul,zmoment,
    Fin.prod_univ_succ]

theorem EvenClose.bias_bound (h : EvenClose f g t ε) {S : Finset (BitString n)}
    (hs : #S ≤ 2*t) (y : BitString n → Bool) :
    |(bias (relative f) (relative g) S y : ℝ)| ≤ ε * 2^n := by
  let A := S.filter fun x => y x
  let xs := fun i => (A.equivFin.symm i).val
  have ha : #A ≤ 2*t := (card_filter_le _ _).trans hs
  have he (u : BooleanFunction n) :
      ∑ i, ∏ x ∈ A, zs (relative u i x) = relativeSum u xs := by
    apply sum_congr rfl
    intro i _
    rw [← prod_coe_sort]
    apply Fintype.prod_equiv A.equivFin
    intro x
    simp only [xs,Equiv.symm_apply_apply]
  rw [bias_eq,he,he]
  rcases Nat.even_or_odd #A with hA|hA
  · rw [relative_even f _ hA,relative_even g _ hA]
    exact h.lower ha hA _
  rw [relative_odd f _ hA,relative_odd g _ hA]
  obtain ⟨a,ha'⟩ := hA
  exact h.lower (by omega) ⟨a+1,by omega⟩ _

theorem Aligned.relative_entries {A C : Finset (BitString n)}
    (h : Aligned (relative f) (relative g) A C (2*k)) :
    Conditioned.Equal f g A C (2*k) := by
  intro xs
  let Y := univ.image xs
  have hy : #Y ≤ 2*k := card_image_le.trans (by simp)
  have he := h Y hy (fun u => ∏ i, zs (u (xs i)))
  have hm (i) : xs i ∈ Y := mem_image_of_mem _ (mem_univ i)
  simp only [sample,clip_apply _ (hm _),relative,zs_xor,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin,pow_mul,zs_sq,one_pow,one_mul] at he
  have hh := congrArg (fun z : ℤ => (z : ℝ)) he
  simpa only [Int.cast_sum,Int.cast_prod,zs_cast,Conditioned.entry] using hh

theorem EvenClose.condition (h : EvenClose f g t ε) (hL : 0 < L)
    (he : ε * 2^n ≤ 2^L) (hr : 8 * (L:ℝ) * (ε * 2^n) ≤ r)
    (hs : (ε * 2^n)^2 < 2 * 2^n) (hc : r + 1 + 2*k ≤ 2*t) :
    ∃ A C : Finset (BitString n), Conditioned.Equal f g A C (2*k) ∧
      (fun _ => false) ∈ A ∧ C.Nonempty := by
  obtain ⟨A,C,⟨a,ha⟩,ht,he⟩ := parity_branch (fun S hS => h.bias_bound hS)
    hL he hr (by simpa [BitString] using hs) hc
  refine ⟨A.image (shift a),C.image (shift a),fun xs => ?_,?_,ht.image _⟩
  · rw [shift_entry,shift_entry,he.relative_entries]
  exact mem_image.mpr ⟨a,ha,shift_self a⟩

theorem EvenClose.transfer (h : EvenClose f g t ε) (hL : 0 < L)
    (he : ε * 2^n ≤ 2^L) (hr : 8 * (L:ℝ) * (ε * 2^n) ≤ r)
    (hs : (ε * 2^n)^2 < 2 * 2^n) (hc : r + 1 + 2*k ≤ 2*t) (hk : 0 < k)
    (hb : 0 < B) (hB : 2^n ≤ B^(2*k)) :
    size f ≤ reconstruction n B (size g) ∧
      batchSize f ≤ reconstruction n B (batchSize g) := by
  obtain ⟨A,C,he,ha,ht⟩ := h.condition hL he hr hs hc
  have hh : #C ≤ B^(2*k) := (card_le_univ C).trans (by simpa [BitString] using hB)
  exact ⟨he.size_le ha ht hb hk hh,Nat.ceil_le.mpr (he.price_le ha ht hb hk hh (Nat.le_ceil _))⟩

end Noise

end QGCT.Masking
