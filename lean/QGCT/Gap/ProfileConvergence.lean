module

public import QGCT.Gap.ProfileRate

/-!
# Quantitative convergence to exact profile invariance

A single optimal exact execution controls the sensitivity gap for
every tolerance. The constructive repair gives a second bound
independent of the execution length.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Filter Topology

variable {n d b t k g r K : ℕ} {p : SubmodPrice n b}
  {S : Pool n} {Z : Multiset (Pool n)}

theorem invariant_le_sensitive (d t : ℕ) (S : Pool n) :
    invariantRate d S ≤ sensitiveRate d t S := by
  obtain ⟨b,hb,p,hp,he,_⟩ := invariant_certificate d S
  rw [← he]
  exact (hp.sensitive t).rate_le hb S

theorem Sensitive.weaken {u : ℕ} (hp : Sensitive d t p) (hu : u ≤ t) : Sensitive d u p := by
  intro S f hf
  have h := hp S f hf
  have hh := Nat.mul_le_mul_right (p.value (insert f S) - p.value S) (Nat.add_le_add_right hu 1)
  rw [Nat.mul_sub,Nat.mul_sub] at hh
  omega

theorem sensitive_antitone (d : ℕ) (S : Pool n) : Antitone (fun t => sensitiveRate d t S) := by
  intro u t hu
  dsimp only
  obtain ⟨b,hb,p,hp,he,_⟩ := sensitive_certificate d t S
  rw [← he]
  exact (hp.weaken hu).rate_le hb S

theorem Mixed.hidden_lower (h : Mixed d (Z+k • {∅}) (Z+k • {S}) g r)
    (hp : Sensitive d t p) (hb : 0 < b) (hh : K*b ≤ p.value S) :
    k*(t+1)*K ≤ (t+1)*g+r := by
  have hs := h.bound (allows_sensitive.mpr hp) (Nat.succ_pos t) hb
  rw [one_mul] at hs
  apply Nat.le_of_mul_le_mul_right _ hb
  rw [Nat.mul_assoc _ K b]
  exact (Nat.mul_le_mul_left _ hh).trans hs

theorem Mixed.hidden_rate (h : Mixed d (Z+k • {∅}) (Z+k • {S}) g r) (t : ℕ) :
    (k : ℝ)*(t+1)*sensitiveRate d t S ≤ (t+1)*g+r := by
  simpa only [sensitiveRate,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_mul,Nat.cast_one,one_mul]
    using h.rate_bound 1 (Nat.succ_pos t)

theorem invariant_execution (d : ℕ) (S : Pool n) :
    ∃ (Z : Multiset (Pool n)) (k g r : ℕ), 0 < k ∧
      Mixed d (Z+k • {∅}) (Z+k • {S}) g r ∧
      (k : ℝ)*invariantRate d S = g ∧
      ∀ t : ℕ, (k : ℝ)*(t+1)*(sensitiveRate d t S-invariantRate d S) ≤ r := by
  obtain ⟨b,hb,p,_,he,Z,k,g,r,hk,hr,hh⟩ := invariant_certificate d S
  have hw : (k : ℝ)*invariantRate d S = g := by
    rw [← he,← mul_div_assoc,div_eq_iff (Nat.cast_pos.mpr hb).ne']
    exact_mod_cast hh
  refine ⟨Z,k,g,r,hk,hr,hw,fun t => ?_⟩
  linarith only [hr.hidden_rate t,congrArg (fun x : ℝ => (t+1)*x) hw]

theorem sensitive_limit (d : ℕ) (S : Pool n) :
    Tendsto (fun t => sensitiveRate d t S) atTop (𝓝 (invariantRate d S)) := by
  obtain ⟨_,k,_,r,hk,_,_,hh⟩ := invariant_execution d S
  have ht : Tendsto (fun t : ℕ => invariantRate d S + (r : ℝ)/k/(↑t+1)) atTop
      (𝓝 (invariantRate d S)) := by
    have hh := ((tendsto_const_nhds (x := (r : ℝ)/k)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).comp (tendsto_add_atTop_nat 1)
    simpa using hh.const_add (invariantRate d S)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun t => invariant_le_sensitive d t S)
  intro t
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  linarith only [hh t]

theorem sensitive_overhead (d t : ℕ) (S : Pool n) :
    ((t : ℝ)+1) * sensitiveRate d t S ≤
      ((t : ℝ)+1+repairCost n d) * invariantRate d S + S.toFinset.card := by
  obtain ⟨b,hb,p,hp,he,_⟩ := sensitive_certificate d t S
  have hu := (repair_invariant hp).rate_le (by positivity) S
  rw [div_le_iff₀ (by positivity)] at hu
  push_cast at hu
  have hh : ((t : ℝ)+1)*p.value S ≤ (repair hp).value S + (S.toFinset.card : ℝ)*b :=
    by exact_mod_cast repair_lower hp S
  rw [← he,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hb)]
  linarith only [hh,hu]

theorem sensitive_factor (hd : 3 ≤ d) (t : ℕ) (hs : S.toFinset.card ≤ patternCount n d) :
    ((t : ℝ)+1) * sensitiveRate d t S ≤
      ((t : ℝ)+1+repairCost n d) * invariantRate d S := by
  obtain ⟨b,hb,p,hp,he,_⟩ := sensitive_certificate d t S
  have hu := (repair_invariant hp).rate_le (by positivity) S
  rw [div_le_iff₀ (by positivity)] at hu
  push_cast at hu
  have hh : ((t : ℝ)+1)*p.value S ≤ (repair hp).value S := by
    exact_mod_cast repair_small hp hd hs
  rw [← he,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr hb)]
  linarith only [hh,hu]

end QGCT.Gap.Slices
