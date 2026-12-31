module

public import QGCT.Masking.QueryFreeCriterion
public import QGCT.Masking.QueryCycleIntegrated

/-!
# Combining unrestricted coherent observations with other schedules

An unrestricted t-query test at any positive bounded XOR power
contributes every length through 2t when b ≥ 2. The comparison is on
the union, so its source can alternate arbitrarily with the width.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Free

open Mixed

variable {U V : Schedule} {b : ℝ} {T : Magnitude.Tests} {f g : Tables}
    {j : ℕ} {r : ℕ → ℕ}

def allTests (V : Schedule) (b : ℝ) : Magnitude.Tests := fun n x y =>
  ∀ t, ∀ c ∈ V n t, Agrees x y c t (1/b^n)

def contributed (V : Schedule) : Schedule :=
  fun n d => {c | c = 1 ∧ ∃ t, d ≤ 2*t ∧ ∃ a ∈ V n t, 0 < a}

def sources (U V : Schedule) := together U (contributed V)

def Limited (V : Schedule) :=
  ∃ j : ℕ, ∀ᶠ n in atTop, ∀ t, ∀ c ∈ V n t, c ≤ j

theorem tolerates (hb : 2 ≤ b) (V : Schedule) :
    Tolerates (contributed V) b (allTests V b) := by
  have he : (2:ℝ)^(1+1:ℕ) ≤ b^2 := by norm_num; nlinarith
  intro a _
  refine Eventually.of_forall ?_
  intro n x y hs _ t c hc E
  have hu : ∀ d ≤ 2*t, ∀ xs : Fin d → BitString n,
      moment y xs ^ c = moment x xs ^ c := by
    intro d hd xs
    rcases Nat.eq_zero_or_pos c with rfl|hp
    · rw [pow_zero,pow_zero]
    exact congrArg (·^c) (hs d ⟨1,⟨rfl,t,hd,c,hc,hp⟩,by decide,he⟩ xs).symm
  rw [Dense.distance,Cycles.observed_eq E hu,sub_self,abs_zero,zero_div]
  exact div_nonneg zero_le_one (pow_nonneg (by linarith) _)

theorem necessary (hb : 2 ≤ b) (ht : Compatible U b T)
    (hp : Magnitude.Preserves (pair T (allTests V b)) size ∨
      Magnitude.Preserves (pair T (allTests V b)) batchSize) :
    Magnitude.Enough (admitted (sources U V) b) := by
  have he : high_capped (contributed V) b := by
    refine ⟨fun _ => 0,by fun_prop,Eventually.of_forall ?_⟩
    rintro n d _ ⟨rfl,_⟩ _ hl
    norm_num at hl
    nlinarith
  exact (ht.tolerates.together (tolerates hb V)).necessary (by linarith)
    (ht.capped.together he) hp

theorem via_free (hb : 2 ≤ b) (hr : Scale r)
    (h : ∀ᶠ n in atTop, ∃ c t, 0 < c ∧ c ≤ j ∧ r n ≤ t ∧
      Agrees (f n) (g n) c t (1/b^n)) : Noise.Comparable f g := by
  let A n c t := 0 < c ∧ c ≤ j ∧ r n ≤ t ∧ Agrees (f n) (g n) c t (1/b^n)
  have hh (n : ℕ) : ∃ c t, (∃ c t, A n c t) → A n c t := by
    by_cases he : ∃ c t, A n c t
    · obtain ⟨c,t,hu⟩ := he
      exact ⟨c,t,fun _ => hu⟩
    exact ⟨0,0,fun h => (he h).elim⟩
  choose C D hw using hh
  have he := h.mono fun n hn => hw n hn
  have hc : ∀ᶠ n in atTop, C n ≤ j := he.mono fun _ hn => hn.2.1
  have hp := (show PolynomiallyBounded (fun _ => j) by fun_prop).mono hc
  have hd : Scale D := Magnitude.scaled hr (he.mono fun _ hn => (min_le_right ..).trans hn.2.2.1)
  have hu : ∀ᶠ n : ℕ in atTop, 1/b^n ≤ 1/2^n :=
    Eventually.of_forall fun n => one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by norm_num) hb n)
  exact Cycles.both_iff.mp (variable_scale hp (he.mono fun _ hn => hn.1) (scaled hc hd) hu)
    f g (he.mono fun _ hn => hn.2.2.2)

theorem sufficient (hb : 2 ≤ b) (ht : Sees U b T) (hv : Limited V)
    (hu : Magnitude.Enough (usable (sources U V) b)) :
    Cycles.Both (pair T (allTests V b)) := by
  have hp : 0 < b := by linarith
  obtain ⟨r,hr,hm⟩ := Magnitude.enough_iff.mp hu
  let W : Schedule := fun n d => {c | c ∈ sources U V n d ∧ d = 2*r n}
  have hw : Magnitude.Enough (usable W b) := by
    apply Magnitude.enough_iff.mpr
    refine ⟨r,hr,?_⟩
    filter_upwards [hm] with n hn
    obtain ⟨c,hc,hl,he⟩ := hn
    exact ⟨c,⟨hc,rfl⟩,hl,he⟩
  let S : Magnitude.Tests := fun n x y => ∀ d, ∀ c ∈ W n d,
    Cycles.Close x y c d (2*(2^c/b)^n)
  have hs : Sees W b S := Eventually.of_forall fun _ _ _ h => h
  rw [Cycles.both_iff]
  intro f g h
  let M n := ∃ t ≥ r n, ∃ c ∈ V n t, 0 < c
  let z : Tables := fun n => if M n then f n else g n
  have hz : Noise.Comparable f z := by
    apply Cycles.both_iff.mp (hs.sufficient hp hw)
    filter_upwards [ht,h] with n hn he
    intro d c hc xs
    unfold z
    split_ifs with ha
    · rw [sub_self,abs_zero]
      positivity
    obtain ⟨hc,rfl⟩ := hc
    rcases hc with hc|⟨rfl,t,hl,c,hc,hc'⟩
    · exact hn _ _ he.1 _ _ hc xs
    exact (ha ⟨t,by omega,c,hc,hc'⟩).elim
  obtain ⟨j,hj⟩ := hv
  have hy : Noise.Comparable z g := by
    apply via_free (j := j+1) hb hr
    filter_upwards [hj,h] with n hn he
    unfold z
    split_ifs with ha
    · obtain ⟨t,hl,c,hc,hc'⟩ := ha
      exact ⟨c,t,hc',(hn _ _ hc).trans (Nat.le_succ _),hl,he.2 _ _ hc⟩
    exact ⟨1,r n,by decide,by omega,le_rfl,fun E => by
      rw [Dense.distance,sub_self,abs_zero,zero_div]; positivity⟩
  exact ⟨hz.1.trans hy.1,hz.2.trans hy.2⟩

theorem joint (hb : 2 ≤ b) (ht : Compatible U b T) (hv : Limited V)
    (he : ∀ᶠ n in atTop, admitted (sources U V) b n ⊆ usable (sources U V) b n) :
    let M := pair T (allTests V b)
    let ok := Magnitude.Enough (admitted (sources U V) b)
    (Magnitude.Preserves M size ↔ ok) ∧ (Magnitude.Preserves M batchSize ↔ ok) := by
  have hs (hu : Magnitude.Enough (admitted (sources U V) b)) :
      Cycles.Both (pair T (allTests V b)) := by
    obtain ⟨r,hr,hm⟩ := Magnitude.enough_iff.mp hu
    apply sufficient hb ht.sees hv
    exact Magnitude.enough_iff.mpr ⟨r,hr,(he.and hm).mono fun _ hn => hn.1 hn.2⟩
  exact ⟨⟨fun h => necessary hb ht (.inl h),fun h => (hs h).1⟩,
    ⟨fun h => necessary hb ht (.inr h),fun h => (hs h).2⟩⟩

end Coherent.Free

end QGCT.Masking
