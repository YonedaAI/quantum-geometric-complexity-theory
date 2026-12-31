module

public import QGCT.Masking.QueryProfileBoundary

/-!
# Three distinct regimes at precision 2⁻ⁿ

Use the half-width reference promise and every power at least five.
Initial support grows as aⁿ up to constants. At the exact support
boundary a=2, the order distinguishes two regimes of difficulty.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

open Mixed (once)

variable {P : Prop} {L z : ℝ}

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H) {T : ℕ → ℕ}

theorem half_five : rate (1/2) 5 = 8 := by
  rw [rate,← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  norm_num

theorem full_support : Sparsify.Geometric id 2 :=
  ⟨1,le_rfl,Eventually.of_forall fun _ => by simp⟩

theorem fifth (hd : PolynomiallyBounded D) (hq : Sparsify.Geometric Q a) (hp : 1 ≤ a)
    (hL : 2 ≤ L) (hz : 1 ≤ z) (r : ℕ) :
    Classification (1/2) rootBudget r (combinedTail h s u 5 D Nat.sqrt Q 2 L z) (2 ≤ a) := by
  apply (tail_tradeoff h s u (by norm_num : (0:ℝ)<1/2) (by norm_num) (by decide : 0<5)
    hd root_short hq hp le_rfl (by rw [half_five]; norm_num) hL hz root_base root_below r).iff
  rw [half_five,and_iff_left root_enough]
  constructor <;> intro h <;> linarith

theorem fifth_low (hd : PolynomiallyBounded D) (hq : Sparsify.Geometric Q a) (hp : 1 ≤ a)
    (he : a < 2) (hL : 2 ≤ L) (hz : 1 ≤ z) (r : ℕ) :
    Everywhere (1/2) r (combinedTail h s u 5 D Nat.sqrt Q 2 L z) := by
  apply tail_exponential h s u (by norm_num) (by norm_num) hd root_short hq hp le_rfl _ hL hz
  rw [half_five]
  linarith

theorem fifth_endpoint (hd : PolynomiallyBounded D) (hL : 2 ≤ L) (hz : 1 ≤ z) (r : ℕ) :
    let M := combinedTail h s u 5 D Nat.sqrt id 2 L z
    Retains size (1/2) rootBudget r M ∧ Retains batchSize (1/2) rootBudget r M :=
  let hw := fifth h s u hd full_support (by norm_num) hL hz r
  ⟨hw.gates.mpr le_rfl,hw.prices.mpr le_rfl⟩

theorem fourth_unbounded (k : ℕ) : ∀ᶠ n in atTop, k < fourth n := by
  filter_upwards [eventually_ge_atTop (((k+1)*(k+1))*((k+1)*(k+1)))] with n hn
  exact Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hn)

theorem fourth_gap (hd : PolynomiallyBounded D) (hL : 2 ≤ L) (hz : 1 ≤ z) (r : ℕ) :
    let M := combinedTail h s u 5 D fourth id 2 L z
    Obstruction (1/2) r rootBudget M ∧ ¬ Exponential (1/2) r M := by
  have ha : (0:ℝ) < 1/2 := by norm_num
  have hl : (1:ℝ)/2 ≤ 1 := by norm_num
  have he : (2:ℝ)^2 < rate (1/2) 5 := by rw [half_five]; norm_num
  have hu := tail_tradeoff h s u ha hl (by decide : 0<5) hd fourth_short full_support
    (by norm_num) le_rfl he hL hz root_base root_below r
  refine ⟨hu.gaps.mpr (fun hh => fourth_fails hh.2),?_⟩
  have hw := tail_profile h s u ha hl (by decide : 0<5) hd fourth_short full_support
    (by norm_num) le_rfl he hL hz
  intro ho
  obtain ⟨k,hk⟩ := (hw.exponential ha hl r).mp ho
  obtain ⟨n,hn,h₁,h₂⟩ := (hk.and_eventually
    ((fourth_unbounded k).and (eventually_gt_atTop k))).exists
  have hh := (Magnitude.le_extent (n := n) (k := fourth n)
    (U := Magnitude.interval (fun n => 2*fourth n) (fun _ => rate (1/2) 5 ≤ 2*2^2) n)
    ⟨le_rfl,by rw [half_five]; norm_num⟩).trans hn
  exact (lt_min h₂ h₁).not_ge hh

end Coherent.Quotients.Fusion

end QGCT.Masking
