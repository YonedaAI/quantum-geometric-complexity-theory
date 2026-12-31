module

public import QGCT.Gap.ProfileSimulation
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.SuperPolynomial

/-!
# Polynomial size for arbitrary profile schedules

There is no growth restriction or monotonicity assumption on d(n).
For multiple outputs the ordinary circuit must physically contain the
requested wires. Their number is accounted for separately.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Filter

variable {n d e s : ℕ} {U : Pool n}

theorem hull_antitone (h : d ≤ e) (S : Pool n) : hull e S ⊆ hull d S := by
  intro f hf x
  let a := Fin.castLEEmb h
  let y : Fin e → BitString n := Function.extend a x (fun _ _ => false)
  obtain ⟨g,hg,he⟩ := mem_hull.mp hf y
  refine ⟨g,hg,funext fun i => ?_⟩
  have hi := congrFun he (a i)
  simpa only [Function.comp_apply,y,a.injective.extend_apply] using hi

theorem Trace.reduce (ht : Trace e U s) (h : d ≤ e) : Trace d U s := by
  induction ht with
  | start => exact Trace.start
  | gate _ o v hv ih => exact ih.gate o v fun i => hull_antitone h _ (hv i)

theorem profile_depth (h : d ≤ e) (S : Pool n) : profileCost d S ≤ profileCost e S := by
  obtain ⟨_,ht,hs⟩ := profileCost_spec e S
  exact profileCost_le (ht.reduce h) (hs.trans (hull_antitone h _))

theorem outputs_le (S : Pool n) : S.toFinset.card ≤ n + poolCost S := by
  obtain ⟨U,c,ht,hu,hc⟩ := feasible 0 S le_rfl
  exact (card_le_card (Set.toFinset_subset_toFinset.mpr hu)).trans
    (ht.card.trans (Nat.add_le_add_left hc _))

abbrev Pools := (n : ℕ) → Pool n
abbrev Functions := (n : ℕ) → BooleanFunction n

variable {D : ℕ → ℕ}

theorem voteCost_poly (hd : PolynomiallyBounded D) :
    PolynomiallyBounded fun n => voteCost n (D n) := by
  have hh : PolynomiallyBounded (fun n => 9*(256*(D n+1)^2*(n+1))+1) := by fun_prop
  apply hh.mono_of_le
  intro n
  change voteCost n (D n) ≤ 9*(256*(D n+1)^2*(n+1))+1
  rw [voteCost,votes_eq]
  omega

theorem stepCost_poly (hd : PolynomiallyBounded D) :
    PolynomiallyBounded fun n => stepCost n (D n) :=
  ((PolynomiallyBounded.const 2).mul (voteCost_poly hd)).add (PolynomiallyBounded.const 1)

theorem libraryFactor_poly (hd : PolynomiallyBounded D) :
    PolynomiallyBounded fun n => libraryFactor n (D n) := by
  unfold libraryFactor Masking.evalCost Masking.stepCost
  fun_prop

theorem profile_of_clipped (S : Pools)
    (hc : PolynomiallyBounded fun n => min (poolCost (S n)) (2^D n)) :
    PolynomiallyBounded fun n => profileCost (D n) (S n) := by
  have hp := libraryFactor_poly (PolynomiallyBounded.id.min D)
  apply (hc.mul (hp.add (PolynomiallyBounded.const 1))).mono
  filter_upwards [hc.eventually_lt_two_pow,eventually_ge_atTop 1] with n hh hn
  by_cases hs : poolCost (S n) ≤ 2^D n
  · rw [min_eq_left hs]
    exact (profile_ordinary _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  rw [min_eq_right (le_of_not_ge hs)] at hh ⊢
  have hd : D n ≤ n := by
    by_contra! h
    exact hh.not_ge (Nat.pow_le_pow_right (by decide) h.le)
  rw [min_eq_right hd]
  apply (profile_ceiling (D n) _ hn).trans
  rw [libraryCost,librarySize,libraryFactor,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem clipped_of_profile (S : Pools)
    (hp : PolynomiallyBounded fun n => profileCost (D n) (S n))
    (ho : PolynomiallyBounded fun n => min (S n).toFinset.card (2^D n)) :
    PolynomiallyBounded fun n => min (poolCost (S n)) (2^D n) := by
  have hd := PolynomiallyBounded.id.min D
  have hb := ((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add hp)).add ho
  have hc := (hp.mul (stepCost_poly hd)).add (ho.mul (voteCost_poly hd))
  apply (hb.add hc).mono
  filter_upwards [hb.eventually_lt_two_pow] with n hh
  let k := min n (D n)
  let b := 2*(n+profileCost (D n) (S n)) + min (S n).toFinset.card (2^D n)
  change b < 2^n at hh
  by_cases hx : 2^D n ≤ b
  · exact (min_le_right _ _).trans (hx.trans (Nat.le_add_right _ _))
  have hm := profile_depth (show k ≤ D n from min_le_right _ _) (S n)
  have he : b < 2^k := by
    rcases le_total n (D n) with h | h
    · simpa only [k,min_eq_left h] using hh
    · simpa only [k,min_eq_right h] using lt_of_not_ge hx
  have hs : 2*(n + profileCost k (S n)) ≤ 2^k :=
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hm n)).trans
      ((Nat.le_add_right _ _).trans he.le)
  have hu : (S n).toFinset.card ≤ 2^D n := by unfold b at hx; omega
  apply (min_le_left _ _).trans
  apply (simulate_pool (S n) hs).trans
  apply le_trans _ (Nat.le_add_left _ _)
  rw [min_eq_left hu]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _

theorem pool_profile_iff (S : Pools) (D : ℕ → ℕ) :
    (PolynomiallyBounded fun n => min (poolCost (S n)) (2^D n)) ↔
    (PolynomiallyBounded fun n => profileCost (D n) (S n)) ∧
    (PolynomiallyBounded fun n => min (S n).toFinset.card (2^D n)) := by
  refine ⟨fun hc => ⟨profile_of_clipped S hc,?_⟩,fun h => clipped_of_profile S h.1 h.2⟩
  apply (PolynomiallyBounded.id.add hc).mono_of_le
  intro n
  change min (S n).toFinset.card (2^D n) ≤ n + min (poolCost (S n)) (2^D n)
  have hh := outputs_le (S n)
  omega


theorem profile_poly_iff (F : Functions) (D : ℕ → ℕ) :
    (PolynomiallyBounded fun n => profileCost (D n) {F n}) ↔
    (PolynomiallyBounded fun n => min (complexity interpretation (single (F n))) (2^D n)) := by
  have hs (n : ℕ) : poolCost {F n} = complexity interpretation (single (F n)) :=
    optimalPrice_singleton (F n)
  simp only [← hs]
  exact ⟨fun h => (pool_profile_iff (fun n => {F n}) D).mpr ⟨h,by simp; fun_prop⟩,
    profile_of_clipped (fun n => {F n})⟩

theorem profile_logarithmic (S : Pools)
    (hd : PolynomiallyBounded fun n => 2^D n) :
    PolynomiallyBounded fun n => profileCost (D n) (S n) :=
  profile_of_clipped S (hd.mono_of_le fun _ => min_le_right _ _)

theorem poly_min_iff {C B : ℕ → ℕ} (hb : SuperPolynomial B) :
    (PolynomiallyBounded fun n => min (C n) (B n)) ↔ PolynomiallyBounded C := by
  refine ⟨?_,fun hc => hc.min B⟩
  rintro ⟨k,hk⟩
  refine ⟨k,?_⟩
  filter_upwards [hk,hb (k+1),eventually_ge_atTop 2] with n hn hh hn2
  have hp : n^k < n^(k+1) := Nat.pow_lt_pow_right (by omega) (by omega)
  change min (C n) (B n) ≤ n^k at hn
  change n^(k+1) ≤ B n at hh
  change C n ≤ n^k
  omega

theorem pool_superlog_iff (S : Pools) (hd : SuperPolynomial fun n => 2^D n) :
    (PolynomiallyBounded fun n => poolCost (S n)) ↔
    (PolynomiallyBounded fun n => profileCost (D n) (S n)) ∧
    (PolynomiallyBounded fun n => (S n).toFinset.card) := by
  simpa only [poly_min_iff hd] using pool_profile_iff S D

theorem profile_superlog_iff (F : Functions) (hd : SuperPolynomial fun n => 2^D n) :
    (PolynomiallyBounded fun n => profileCost (D n) {F n}) ↔
    (PolynomiallyBounded fun n => complexity interpretation (single (F n))) :=
  (profile_poly_iff F D).trans (poly_min_iff hd)

end QGCT.Gap.Slices
