module

public import QGCT.Window.Orbit
public import QGCT.Window.Arithmetic
public import QGCT.Moments.Layouts

/-!
# One constant-margin witness for four tests and a robust reading
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Window

open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Batch QGCT.Masking QGCT.Moments QGCT.Voting

variable {n m q s : ℕ} {f : BooleanFunction n} {H : BooleanFunction n → Prop}

open Matrix FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic
open scoped PowerSeries.WithPiTopology

variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {e : ℕ} [NeZero e] {G : Subgroup (Gal(Extension F p e / F))}
    [Fintype (Gal(Extension F p e / F) ⧸ G)] [DecidableEq (Gal(Extension F p e / F) ⧸ G)]
    (h : 2 ∣ Nat.card G) (u : CosetSection G)

open QGCT.TensorPricing QGCT.GeometricComplexity.Orbit Filter
variable {E : Type*} [PseudoMetricSpace E] (x y : E)

/-- All perturbations at a fixed flag can be considered at once. -/
def noise : Reading := fun _ b => ∀ v : ℝ, |v - Phase.born b| ≤ 1/8 → v < 7/8

theorem reliable_noise : Reliable noise where
  accepts := by
    intro m hm b h v hv
    linarith [(count_upper hm _).mpr h.2,(abs_le.mp hv).2]
  excludes := by
    intro m hm h
    have hv := h (7/8) (by
      rw [Phase.born_eq,Fintype.card_fin,all_count,div_self (by positivity)]
      norm_num)
    exact hv.false

def joint (Q : Place F) : Reading := fun m b =>
  noise m b ∧ probabilityTest m b ∧ bondTest x y m b ∧
  (∀ i : Fin (tagCut m) ↪ Option (Fin m), Vanishes (minor i i) (Phase.pointed b)) ∧
  euler h u m b ∧ localTest h u Q m b

theorem joint_iff (hxy : 0 < dist x y) (Q : Place F)
    (hq : Odd (degree Q / Nat.gcd G.index (degree Q))) (hm : 0 < m) (b : Fin m → Bool) :
    joint h u x y Q m b ↔ Moderate b := by
  refine ⟨fun ha => (euler_iff h u b).mp ha.2.2.2.2.1,fun ha => ?_⟩
  exact ⟨reliable_noise.accepts hm b ha,reliable_probability.accepts hm b ha,
    (reliable_bond hxy).accepts hm b ha,
    fun i => minor_vanishes i i (reliable_rank.accepts hm b ha),
    (euler_iff h u b).mpr ha,(local_iff h u Q hq b).mpr ha⟩

theorem reliable_joint (hxy : 0 < dist x y) (Q : Place F)
    (hq : Odd (degree Q / Nat.gcd G.index (degree Q))) : Reliable (joint h u x y Q) where
  accepts hm b := (joint_iff h u x y hxy Q hq hm b).mpr
  excludes hm hb := reliable_noise.excludes hm hb.1

theorem joint_criterion (hxy : 0 < dist x y) (Q : Place F)
    (hq : Odd (degree Q / Nat.gcd G.index (degree Q))) :
    (¬ NP encBits ⊆ PPolyOn encBits) ↔
      ∃ D : Description, Ordinary (joint h u x y Q) D.language.slice :=
  (reliable_joint h u x y hxy Q hq).np_criterion

/-- In the same comparison a single sufficiently long tensor block works
for all labels. Here K is the field of the tensor network. -/
theorem three_sites (A : Sites E) (K : Type*) [Field K] :
    ∀ᶠ t : ℕ in atTop, ∀ b : Fin m → Bool, Moderate b →
      A.fits K (Phase.pointed b).rank (tagCut m) t := by
  apply eventually_all.mpr
  intro b
  by_cases hb : Moderate b
  · have hr : 2 ≤ (Phase.pointed b).rank := by
      rw [Phase.rank_pointed]
      have ht := hb.1
      omega
    filter_upwards [A.fits_eventually K hr ((tag_rank_iff b).mpr hb.2)] with t ht
    exact fun _ => ht
  exact Eventually.of_forall fun _ h' => (hb h').elim
end QGCT.Window
