module

public import QGCT.Gap.ProfileDual

/-!
# Exact operational prices for profile restrictions

The infimum of positive batch averages equals the best normalized
integer price. A finite execution returning a reserve exactly attains
this value, with visible and invisible operations counted separately.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Filter Topology

variable {n d a z b t k g r : ℕ} {p : SubmodPrice n b}
  {S : Pool n} {Z : Multiset (Pool n)}

def profileRate (d a z : ℕ) (S : Pool n) :=
  rate (profileRules n d a z) ∅ S / a

def invariantRate (d : ℕ) (S : Pool n) := profileRate d 1 0 S

def sensitiveRate (d t : ℕ) (S : Pool n) := profileRate d (t+1) 1 S

theorem profile_average_tendsto (d a z : ℕ) (S : Pool n) :
    Tendsto (fun N => averageCost (profileRules n d a z) ∅ S N / a) atTop
      (𝓝 (profileRate d a z S)) := by
  obtain ⟨_,_,_,ht,_⟩ := finite_rate (profile_access n d a z) S
  exact ht.div_const _

theorem scaledScore_cast (a : ℕ) (p : SubmodPrice n b) (S : Pool n) :
    (↑(scaledScore a p S) : ℝ) = (a : ℝ)*((p.value S : ℝ)/b) := by
  rw [scaledScore,Rat.cast_mul,score_cast,Rat.cast_natCast]

theorem Allows.rate_le (hp : Allows d a z p) (ha : 0 < a) (hb : 0 < b) (S : Pool n) :
    (p.value S : ℝ)/b ≤ profileRate d a z S := by
  have hh := feasible_rate_le (profile_access _ _ _ _) (hp.feasible ha hb) S
  rw [scaledScore_empty,sub_zero,scaledScore_cast] at hh
  rw [profileRate,le_div_iff₀ (Nat.cast_pos.mpr ha),mul_comm]
  exact hh

theorem profile_certificate (d z : ℕ) (ha : 0 < a) (S : Pool n) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : SubmodPrice n b, Allows d a z p ∧
      (p.value S : ℝ)/b = profileRate d a z S ∧
      ∃ (Z : Multiset (Pool n)) (k g r : ℕ), 0 < k ∧
        Mixed d (Z+k • {∅}) (Z+k • {S}) g r ∧ k*a*p.value S = (a*g+z*r)*b := by
  obtain ⟨b,hb,p,hp,ho⟩ := profile_optimal d z ha S
  have ht := ho.rate_eq (profile_access _ _ _ _)
  rw [scaledScore_empty,sub_zero,scaledScore_cast] at ht
  obtain ⟨Z,k,c,hk,hr,he⟩ := ho.certificate
  obtain ⟨g,r,hm,rfl⟩ := run_mixed_iff.mp hr
  refine ⟨b,hb,p,hp,?_,Z,k,g,r,hk,hm,?_⟩
  · rw [profileRate,ht,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr ha).ne']
  rw [scaledScore_empty,sub_zero,scaledScore,score,← mul_assoc,← mul_div_assoc,
    div_eq_iff (Nat.cast_pos.mpr hb).ne'] at he
  exact_mod_cast he

theorem Mixed.bound (h : Mixed d (Z+k • {∅}) (Z+k • {S}) g r)
    (hp : Allows d a z p) (ha : 0 < a) (hb : 0 < b) :
    k*a*p.value S ≤ (a*g+z*r)*b := by
  have hh := (h.weighted a z).reserve_bound (hp.feasible ha hb)
  rw [scaledScore_empty,sub_zero,scaledScore,score,← mul_assoc,← mul_div_assoc,
    div_le_iff₀ (Nat.cast_pos.mpr hb)] at hh
  exact_mod_cast hh

theorem Mixed.rate_bound (h : Mixed d (Z+k • {∅}) (Z+k • {S}) g r) (z : ℕ)
    (ha : 0 < a) : (k : ℝ)*a*profileRate d a z S ≤ ((a*g+z*r : ℕ) : ℝ) := by
  obtain ⟨b,hb,p,hp,he,_⟩ := profile_certificate d z ha S
  rw [← he,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast h.bound hp ha hb

theorem invariant_certificate (d : ℕ) (S : Pool n) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : SubmodPrice n b, ProfileInvariant d p.value ∧
      (p.value S : ℝ)/b = invariantRate d S ∧
      ∃ (Z : Multiset (Pool n)) (k g r : ℕ), 0 < k ∧
        Mixed d (Z+k • {∅}) (Z+k • {S}) g r ∧ k*p.value S = g*b := by
  simpa only [invariantRate,allows_exact,mul_one,one_mul,zero_mul,add_zero]
    using profile_certificate d 0 (by decide : 0 < 1) S

theorem sensitive_certificate (d t : ℕ) (S : Pool n) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : SubmodPrice n b, Sensitive d t p ∧
      (p.value S : ℝ)/b = sensitiveRate d t S ∧
      ∃ (Z : Multiset (Pool n)) (k g r : ℕ), 0 < k ∧
        Mixed d (Z+k • {∅}) (Z+k • {S}) g r ∧ k*(t+1)*p.value S = ((t+1)*g+r)*b := by
  simpa only [sensitiveRate,allows_sensitive,one_mul]
    using profile_certificate d 1 (Nat.succ_pos t) S

theorem ProfileInvariant.rate_le (hp : ProfileInvariant d p.value) (hb : 0 < b) (S : Pool n) :
    (p.value S : ℝ)/b ≤ invariantRate d S :=
  (allows_exact.mpr hp).rate_le (by decide) hb S

theorem Sensitive.rate_le (hp : Sensitive d t p) (hb : 0 < b) (S : Pool n) :
    (p.value S : ℝ)/b ≤ sensitiveRate d t S :=
  (allows_sensitive.mpr hp).rate_le (Nat.succ_pos t) hb S

end QGCT.Gap.Slices
