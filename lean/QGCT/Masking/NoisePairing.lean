module

public import QGCT.Masking.NoiseCosets

/-!
# Differencing one translated sign tensor

Pair slots separated by a common displacement. The paired tensor
measures all moments of the difference function, including odd ones.
Each nontrivial difference doubles the supply of periods.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Noise

variable {n d m k : ℕ} {f g : BooleanFunction n} {ε : ℝ} {v : BitString n}

def signs (f : BooleanFunction n) (x : BitString n) := zs (f x)

def multiplicity (f : BooleanFunction n) := #(periods (signs f))

theorem multiplicity_pos (f : BooleanFunction n) : 0 < multiplicity f := by
  exact card_pos.mpr ⟨origin n,mem_periods.mpr fun x => by rw [shift_origin]⟩

theorem Low.empty (r : ℕ) : Low r (emptyTable n) := by
  cases r
  · exact fun _ => rfl
  exact Low.const _ _

theorem multiplicity_diff (h : ¬ Low d (diff f v)) :
    2 * multiplicity f ≤ multiplicity (diff f v) := by
  have he : signs (diff f v) = derivative (signs f) v := by
    funext x
    simp [diff,signs,derivative,combine,translates,zs_xor]
  rw [multiplicity,multiplicity,he]
  apply periods_double
  intro hv
  have hu : diff f v = emptyTable n := by
    funext x
    have hx : f (shift v x) = f x := zs_injective (mem_periods.mp hv x)
    simp [diff,combine,translates,hx,emptyTable]
  exact h (hu.symm ▸ Low.empty d)

theorem diff_moment (f : BooleanFunction n) (v : BitString n) (xs : Fin m → BitString n) :
    moment (diff f v) xs = moment f (paired v xs) := by
  have he : signs (diff f v) = defect f v false := by
    funext x
    simp [signs,diff,combine,translates,zs_xor,defect]
  have hu : zmoment (diff f v) xs = zmoment f (paired v xs) := by
    change ∑ a, experiment (signs (diff f v)) xs a = _
    rw [he,defect_moment,zs_false,one_pow,one_mul]
  rw [← zmoment_cast,← zmoment_cast,hu]

theorem EvenClose.diff (h : EvenClose f g k ε) (v : BitString n) :
    EntryClose (Noise.diff f v) (Noise.diff g v) k ε := by
  intro m hm xs
  rw [diff_moment,diff_moment,div_le_iff₀ (by positivity : (0:ℝ) < 2^n)]
  simpa only [Int.cast_sub,zmoment_cast] using
    h.lower (by omega) ⟨m,rfl⟩ (paired v xs)

theorem EntryClose.diff (h : EntryClose f g d ε) (hk : 2*k ≤ d) (v : BitString n) :
    EntryClose (Noise.diff f v) (Noise.diff g v) k ε :=
  EvenClose.diff (fun xs => h _ hk xs) v

theorem constant_gap (hg : Low 1 g) (h : ¬ Low 0 (combine f g)) (k : ℕ) :
    ∃ m ≤ k, ∃ xs : Fin m → BitString n,
      2 * ((min (2^n) (k * multiplicity (combine f g)) : ℕ) : ℝ) ≤
        |moment f xs - moment g xs| := by
  let s := signs (combine f g)
  have hs (x) : s x * s x = 1 := by rw [← sq]; exact zs_sq _
  have hn : ∃ x, s x ≠ 1 := by
    by_contra! he
    exact h (fun x => zs_injective ((he x).trans zs_false.symm))
  obtain ⟨m,hm,xs,hx⟩ := amplify_periods hs hn k
  let b := zs (g (origin n)) ^ m
  have hb : |b| = 1 := by unfold b; cases g (origin n) <;> simp [abs_pow]
  have he (a) : experiment s xs a = (∏ i, zs (f (shift a (xs i)))) * b := by
    simp only [experiment,s,signs,combine,zs_xor,hg.constant,prod_mul_distrib,
      prod_const,card_univ,Fintype.card_fin,b]
  have hu : (2:ℤ)^n = zmoment g xs * b := by
    have hb' : b*b = 1 := by rw [← sq,← sq_abs,hb,one_pow]
    simp only [zmoment,hg.constant,prod_const,card_univ,Fintype.card_fin]
    change (2:ℤ)^n = (∑ _ : BitString n, b) * b
    simp [mul_assoc,hb',BitString]
  have ht : (2:ℤ) * (min (2^n) (k * multiplicity (combine f g)) : ℕ) ≤
      |zmoment f xs - zmoment g xs| := by
    simp only [he,← sum_mul] at hx
    change zmoment f xs * b ≤ (2:ℤ)^n - 2 *
      (min (2^n) (k * multiplicity (combine f g)) : ℕ) at hx
    rw [hu] at hx
    rw [abs_sub_comm,← mul_one |zmoment g xs - zmoment f xs|,← hb,← abs_mul,sub_mul]
    exact le_trans (by omega) (le_abs_self _)
  refine ⟨m,hm,xs,?_⟩
  rw [← zmoment_cast,← zmoment_cast]
  exact_mod_cast ht

end Noise

end QGCT.Masking
