module

public import QGCT.Quantum.SatEntropyTop
public import QGCT.Quantum.SatRobustTop
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exact entropy of the support sets of erroneous unit inputs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function Asymptotics
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ElementDistinctness
open QGCT.Quantum.SatRoute QGCT.Quantum.SatRobust
open scoped Classical

namespace QGCT.Quantum.SatEntropy

variable {d L M n : ℕ} {σ : Signature} {B : Interpretation σ Bool} {C : Circuit σ L 1}
variable {R : Type} [CommRing R]

/-- Width of the support order on the erroneous canonical unit inputs. -/
def errorWidth (C : Circuit σ L 1) (B : Interpretation σ Bool) :=
  ((wrong C B).powerset.filter Independent).sup Finset.card

lemma errorWidth_lower (hs : Separated C B d) : 2^d ≤ errorWidth C B := by
  obtain ⟨e,he,hi⟩ := hs
  let U := univ.image e
  have hc : U.card = 2^d := by
    unfold U
    rw [card_image_of_injective _ e.injective]
    simp [BitString]
  have hu : U ⊆ wrong C B := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact (he u).1
  have hj : Independent U := by
    intro x hx y hy hxy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact congrArg e (hi u v hxy)
  exact hc.symm.trans_le
    (le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hu,hj⟩))

lemma errorWidth_le (C : Circuit σ L 1) (B : Interpretation σ Bool) :
    errorWidth C B ≤ ((wrong C B).image (@SatRobust.support L)).card := by
  refine Finset.sup_le fun U hU => ?_
  obtain ⟨hs,hi⟩ := mem_filter.mp hU
  have hj : Set.InjOn (@SatRobust.support L) ↑U :=
    fun x hx y hy he => hi x hx y hy (le_of_eq he)
  rw [← card_image_of_injOn hj]
  exact card_le_card (image_mono _ (mem_powerset.mp hs))

lemma support_card_le (U : Finset (BitString L)) :
    (U.image (@SatRobust.support L)).card ≤ count L := by
  have hh : U.image (@SatRobust.support L) = (U.image keys).image (fun s : Finset ℕ => (s : Set ℕ)) := by
    rw [image_image]
    exact image_congr fun x _ => support_eq x
  rw [hh]
  exact card_image_le.trans (card_le_card (image_mono _ (subset_univ _)))

theorem squeeze_rate (f : ℕ → ℕ)
    (hl : ∀ δ : ℝ, 1/16 ≤ δ → δ < 1/8 → ∀ᶠ L : ℕ in atTop, 2^⌊δ*L⌋₊ ≤ f L)
    (hu : ∀ L, f L ≤ count L) :
    Tendsto (fun L : ℕ => Real.logb 2 (f L) / L) atTop (nhds (1/8)) := by
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => ?_⟩
  · let δ := max (1/16) ((r+1/8)/2)
    have hm : r < δ := lt_of_lt_of_le (by linarith : r < (r+1/8)/2) (le_max_right _ _)
    have hd : δ < 1/8 := max_lt (by norm_num) (by linarith)
    have ht : Tendsto (fun L : ℕ => (δ-r)*L) atTop atTop :=
      Tendsto.const_mul_atTop (sub_pos.mpr hm) tendsto_natCast_atTop_atTop
    filter_upwards [hl δ (le_max_left _ _) hd,ht.eventually (eventually_gt_atTop 1),
      eventually_gt_atTop 0] with L hv hh hL
    have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
      (show (2:ℝ)^⌊δ*L⌋₊ ≤ f L by exact_mod_cast hv)
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at he
    exact (lt_div_iff₀ (by exact_mod_cast hL : (0:ℝ) < L)).mpr
      (by linarith only [Nat.lt_floor_add_one (δ*L),hh,he])
  filter_upwards [hl (1/16) le_rfl (by norm_num),count_upper hr,eventually_gt_atTop 0]
    with L hp hi hL
  have hv : 0 < (f L:ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) hp
  have hh := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) hv
    (show (f L:ℝ) < 2^⌊r*L⌋₊ by exact_mod_cast (hu L).trans_lt hi)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hh
  have hr' : 0 < r := by linarith
  exact (div_lt_iff₀ (by exact_mod_cast hL : (0:ℝ) < L)).mpr
    (hh.trans_le (Nat.floor_le (by positivity)))

/-- The circuits and even their gate signatures may change arbitrarily
with the length. The two rates count a largest incomparable subfamily
and all distinct error supports on SatRobust.wrong, respectively. -/
theorem error_rates (hard : TaggedPermutationHard R) :
    ∃ a : ℝ, 0 < a ∧ ∀ {sig : ℕ → Signature} (B : ∀ L, Interpretation (sig L) Bool)
      (C : ∀ L, Circuit (sig L) L 1),
      (∀ᶠ L in atTop, (C L).FanInAtMost 2) →
      (fun L => ((C L).size : ℝ)) =o[atTop] (fun L => (L:ℝ) * (Real.logb 2 L)^a) →
      Tendsto (fun L => Real.logb 2 (errorWidth (C L) (B L)) / L) atTop (nhds (1/8)) ∧
      Tendsto (fun L => Real.logb 2 (((wrong (C L) (B L)).image (@SatRobust.support L)).card) / L)
        atTop (nhds (1/8)) := by
  obtain ⟨a,ha,ht⟩ := robust hard
  refine ⟨a,ha,?_⟩
  intro sig B C hf hs
  have h (δ : ℝ) (hl : 1/16 ≤ δ) (hu : δ < 1/8) :
      ∀ᶠ L : ℕ in atTop, 2^⌊δ*L⌋₊ ≤ errorWidth (C L) (B L) := by
    obtain ⟨c,hc,hq⟩ := ht δ hl hu
    filter_upwards [hf,hq,hs.bound hc,eventually_ge_atTop 1] with L hh hv hb hL
    have hp := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by exact_mod_cast hL : (1:ℝ) ≤ L)
    apply errorWidth_lower
    apply (hv (B L) (C L) hh _).1
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (C L).size),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hp a)),mul_assoc] using hb
  constructor
  · exact squeeze_rate _ h (fun L => (errorWidth_le _ _).trans (support_card_le _))
  apply squeeze_rate _ _ (fun L => support_card_le _)
  intro δ hl hu
  filter_upwards [h δ hl hu] with L hL
  exact hL.trans (errorWidth_le _ _)

lemma linear_little {a : ℝ} (ha : 0 < a) :
    (fun L : ℕ => (L:ℝ)) =o[atTop] (fun L => (L:ℝ) * (Real.logb 2 L)^a) := by
  have ht : Tendsto (fun L : ℕ => (Real.logb 2 L)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp ((Real.tendsto_logb_atTop
      (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
  refine IsLittleO.of_bound ?_
  intro c hc
  filter_upwards [ht.eventually (eventually_ge_atTop (1/c)),eventually_ge_atTop 1] with L hb hL
  have hp := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by exact_mod_cast hL : (1:ℝ) ≤ L)
  rw [norm_mul,Real.norm_eq_abs ((Real.logb 2 L)^a),abs_of_nonneg (Real.rpow_nonneg hp a)]
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hb) (norm_nonneg (L:ℝ))]

theorem linear_errors (hard : TaggedPermutationHard (ZMod 2))
    {sig : ℕ → Signature} (B : ∀ L, Interpretation (sig L) Bool)
    (C : ∀ L, Circuit (sig L) L 1)
    (hf : ∀ᶠ L in atTop, (C L).FanInAtMost 2)
    (hs : (fun L => ((C L).size : ℝ)) =O[atTop] (fun L => (L:ℝ))) :
    Tendsto (fun L => Real.logb 2 (errorWidth (C L) (B L)) / L) atTop (nhds (1/8)) ∧
    Tendsto (fun L => Real.logb 2 (((wrong (C L) (B L)).image (@SatRobust.support L)).card) / L)
      atTop (nhds (1/8)) := by
  obtain ⟨a,ha,ht⟩ := error_rates hard
  exact ht B C hf (hs.trans_isLittleO (linear_little ha))

end QGCT.Quantum.SatEntropy
