module

public import QGCT.Cuts.Minimum

/-!
# Two successive projection cuts give a quadratic bound
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

variable {X : Type*} [DecidableEq X] {U M B D : Finset X} {x : X}
variable {F : Finset (Finset X)} {v : Finset X → ℝ} {δ : ℝ}

namespace Bound

variable (h : Bound U x F v δ)

include h

theorem double {E : Finset X} (hd : D ∈ F) (he : E ∈ F)
    (hs : 7*(D ∩ E).card ≤ 3*U.card) :
    v {x} - v U ≤ 4 * jump v D E := by
  have hn : ¬ Green U v δ (D ∩ E) := by
    intro hg
    exact hs.not_gt (h.large (inter_subset_left.trans (h.oriented D hd).1)
      (mem_inter.mpr ⟨(h.oriented D hd).2,(h.oriented E he).2⟩) hg)
  have hh : ((D ∩ E).card:ℝ) ≤ U.card := by
    exact_mod_cast card_le_card (inter_subset_left.trans (h.oriented D hd).1)
  have hu : (1:ℝ) ≤ U.card := by exact_mod_cast h.size
  unfold Green at hn
  have hu' := mul_le_mul_of_nonneg_right hu h.pos.le
  have hh' := mul_le_mul_of_nonneg_right hh h.pos.le
  have hj : v (D ∩ E) - v D ≤ jump v D E := le_max_left _ _
  linarith only [hn,hu',hh',hj,h.first hd,h.gap]

theorem second (hd : D ∈ F) (hs : 7*D.card < 4*U.card) :
    U.card * (v {x} - v U) ≤ 20 * ∑ E ∈ F, jump v D E := by
  obtain ⟨M,hm,_,_,hc,ht⟩ := h.minimum (h.oriented D hd).1
    (h.oriented D hd).2 (h.probe_green hd)
  have hx : (U.card:ℝ) ≤ 5 * (cutting F M).card := by exact_mod_cast hc
  have hp : 0 ≤ v {x} - v U := by rw [h.gap]; have := h.pos; positivity
  have hh : ∑ _E ∈ cutting F M, (v {x} - v U) ≤ ∑ E ∈ cutting F M, 4 * jump v D E :=
    sum_le_sum fun E he => h.double hd (mem_filter.mp he).1 (small_inter hm hs (ht _ he))
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  have hh' : ∑ E ∈ cutting F M, jump v D E ≤ ∑ E ∈ F, jump v D E :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => jump_nonneg _ _ _)
  linarith only [mul_le_mul_of_nonneg_right hx hp,hh,hh']

theorem quadratic :
    (U.card:ℝ)^2 * (v {x} - v U) ≤ 100 * ∑ B ∈ U.powerset, ∑ E ∈ F, jump v B E := by
  obtain ⟨M,_,_,_,hc,ht⟩ := h.minimum (Subset.refl U) h.inside h.origin
  have hx : (U.card:ℝ) ≤ 5 * (cutting F M).card := by exact_mod_cast hc
  have hp : 0 ≤ (U.card:ℝ) * (v {x} - v U) := by rw [h.gap]; have := h.pos; positivity
  have hh : ∑ _D ∈ cutting F M, U.card * (v {x} - v U) ≤
      ∑ D ∈ cutting F M, 20 * ∑ E ∈ F, jump v D E :=
    sum_le_sum fun D hd => h.second (mem_filter.mp hd).1 (ht D hd).2.2.1
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
  have hsub : cutting F M ⊆ U.powerset := fun D hd =>
    mem_powerset.mpr (h.oriented D (mem_filter.mp hd).1).1
  have hh' : ∑ D ∈ cutting F M, ∑ E ∈ F, jump v D E ≤
      ∑ B ∈ U.powerset, ∑ E ∈ F, jump v B E :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sum_nonneg fun _ _ => jump_nonneg _ _ _)
  linarith only [mul_le_mul_of_nonneg_right hx hp,hh,hh']

end Bound

end QGCT.Cuts
