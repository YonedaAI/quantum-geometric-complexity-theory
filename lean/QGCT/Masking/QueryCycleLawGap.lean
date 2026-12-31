module

public import QGCT.Masking.QueryCycleLawTests

/-!
# A simultaneous lower bound against adaptive experiments

The high-power measurements have a strict precision margin. This
absorbs the number of possible paths at any sublinear order. The
low-power measurements match exactly, with no order bound on them.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Mixed

variable {U : Schedule} {n j c d : ℕ} {a b : ℝ} {f g : BooleanFunction n}
  {T : Magnitude.Tests}

theorem adaptive_bound (hb : 0 < b) (ha : 0 < a) (hd : (2:ℝ)^d ≤ (a/b)^n)
    (h : Reads (down U) a n f g) (hc : c ∈ U n d) :
    Cycles.Adaptive f g c d (1/b^n) := by
  intro m hm P
  have hh : ∀ k ≤ m, ∀ xs : Fin k → BitString n,
      |moment f xs ^ c - moment g xs ^ c| / (2^n)^c ≤ 1/a^n :=
    fun k hk => h k c ⟨d,hk.trans hm,hc⟩
  apply (P.tv_close hh).trans
  apply (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
  rw [div_pow,le_div_iff₀ (by positivity)] at hd
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm)
    (by positivity : 0 ≤ b^n)).trans hd

theorem margin (h : b^2 < 2^(j+2)) :
    ∃ a : ℝ, b < a ∧ a^2 < 2^(j+2) := by
  obtain ⟨a,ha,h₁,h₂⟩ := exists_pow_btwn (by decide : 2 ≠ 0) h (by positivity)
  exact ⟨a,lt_of_pow_lt_pow_left₀ 2 ha.le h₁,h₂⟩

def Tolerates (U : Schedule) (b : ℝ) (T : Magnitude.Tests) :=
  ∀ a : ℝ, b < a → ∀ᶠ n in atTop, ∀ f g,
    Magnitude.Signed (admitted U b n) f g → Reads U a n f g → T n f g

theorem Tolerates.necessary (ht : Tolerates U b T) (hb : 0 < b) (hc : high_capped U b)
    (hp : Magnitude.Preserves T size ∨ Magnitude.Preserves T batchSize) :
    Magnitude.Enough (admitted U b) := by
  obtain ⟨j,hj,he⟩ := cutoff b
  obtain ⟨a,ha,hw⟩ := margin hj
  have hh : admitted U b = Uses U j := by
    ext n d
    exact exists_congr fun c => and_congr_right fun _ => and_congr_right fun h => (he c h).symm
  rw [hh]
  apply required_of _ (hb.trans ha) hw _ hp
  · obtain ⟨D,hd,hD⟩ := hc
    refine ⟨D,hd,hD.mono fun n hn d c hu hl => hn d c hu (by omega) ?_⟩
    exact lt_of_not_ge (fun h => hl.not_ge ((he c (by omega)).mpr h))
  rw [← hh]
  exact ht a ha

theorem PrefixSmall.capped (hc : PrefixSmall U b) : high_capped (down U) b := by
  obtain ⟨D,hD,hc⟩ := hc
  have hd : PolynomiallyBounded D :=
    (show PolynomiallyBounded (fun n : ℕ => n) by fun_prop).mono
      (by filter_upwards [hD 1] with _ h; simpa only [one_mul] using h)
  refine ⟨D,hd,hc.mono fun _ hn d c hu hp h => ?_⟩
  obtain ⟨m,hm,hu⟩ := hu
  exact hm.trans (hn m c hu hp h)

theorem Probes.tolerates (ht : Probes U b T) (hb : 0 < b) (hc : PrefixSmall U b) :
    Tolerates (down U) b T := by
  intro a ha
  obtain ⟨D,hD,hc⟩ := hc
  filter_upwards [hc,subexp hD ((one_lt_div hb).mpr ha)] with n hn hr
  intro f g hs hh
  apply ht.high
  intro d c hu
  by_cases h : 0 < c ∧ b^2 < 2^(c+1)
  · exact adaptive_bound hb (hb.trans ha)
      ((pow_le_pow_right₀ (by norm_num) (hn d c hu h.1 h.2)).trans hr) hh hu
  intro m hm P
  have he : ∀ k ≤ m, ∀ xs : Fin k → BitString n, moment f xs ^ c = moment g xs ^ c := by
    intro k hk xs
    rcases Nat.eq_zero_or_pos c with rfl|hp
    · rw [pow_zero,pow_zero]
    exact congrArg (·^c) (hs k ⟨c,⟨d,hk.trans hm,hu⟩,hp,le_of_not_gt fun he => h ⟨hp,he⟩⟩ xs)
  rw [P.tv_zero he]
  positivity

theorem Probes.necessary (ht : Probes U b T) (hb : 0 < b) (hc : PrefixSmall U b)
    (hp : Magnitude.Preserves T size ∨ Magnitude.Preserves T batchSize) :
    Magnitude.Enough (admitted (down U) b) :=
  (ht.tolerates hb hc).necessary hb hc.capped hp

end Coherent.Mixed

end QGCT.Masking
