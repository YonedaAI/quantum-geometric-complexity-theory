module

public import QGCT.Masking.QuerySignalCriterion

/-!
# Joint adaptive and bounded coherent tests in the lower-order obstruction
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


def paired_tests (D : ℕ → ℕ) (c : ℕ) (b L z : ℝ) :=
  pair (Mixed.adaptive (once D c) b) (Mixed.coherent (once D c) (Mixed.physical L z) b)

theorem down_window (h : Free.Window W) : Free.Window (Mixed.down W) := by
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨D,hD,?_⟩
  filter_upwards [hd] with n hn
  rintro d c ⟨t,ht,hc⟩ hp
  obtain ⟨hu,hv⟩ := hn _ _ hc hp
  exact ⟨ht.trans hu,hv⟩

theorem doubled_window (h : Free.Window W) : Free.Window (Mixed.doubled W) := by
  obtain ⟨D,hD,hd⟩ := h
  refine ⟨fun n => 2*D n,by fun_prop,?_⟩
  filter_upwards [hd] with n hn
  rintro d c ⟨t,ht,hc⟩ hp
  obtain ⟨hu,hv⟩ := hn _ _ hc hp
  exact ⟨ht.trans (Nat.mul_le_mul_left _ hu),by omega⟩

theorem EditTolerance.paired (hb : 0<b) (he : b<2) (hL : 2≤L) (hz : 1≤z)
    (hd : Short D) (c : ℕ) : EditTolerance b (paired_tests D c b L z) := by
  have hw := once_window hd.poly c
  exact (EditTolerance.compatible hb he (down_window hw)
      ((Mixed.adaptive_probes _ _).compatible hb (hd.small b c)).tolerates).union
    (EditTolerance.compatible hb he (doubled_window hw)
      (Mixed.physical_tests hb (hd.small b c) hL hz).tolerates)

theorem Conditional.paired (hα : 0<α) (hl : α≤1) (hb : 1≤b) (hc : 0<c)
    (hL : 2≤L) (hz : 1≤z) (hd : Short D) :
    Conditional α (Magnitude.interval (fun n => 2*D n) (fun _ => rate α c ≤ b^2))
      (paired_tests D c b L z) := by
  have ht := (Conditional.transcripts hα hl hb (hd.small _ c)
    (Mixed.adaptive_probes _ _)).union (Conditional.physical hα hl hb (hd.small _ c) hL hz)
  have he (P : Prop) :
      Joint.union (Magnitude.interval D (fun _ => P))
        (Magnitude.interval (fun n => 2*D n) (fun _ => P)) =
        Magnitude.interval (fun n => 2*D n) (fun _ => P) := by
    ext n d
    exact ⟨fun h => h.elim (fun he => ⟨he.1.trans (Nat.le_mul_of_pos_left _ (by decide)),he.2⟩)
      id,Or.inr⟩
  rw [Mixed.admitted_once hc,Mixed.admitted_doubled hc,admitted_iff hα (by positivity),he] at ht
  exact ht

theorem powered_coverage (hA : Base A) (hf : BelowFull A) :
    Fits A (load (Magnitude.interval (fun n => 2*D n) (fun _ => P))) ↔
      P ∧ Coverage A D := by
  by_cases h : P
  · rw [← Coverage.double]
    simpa only [h,true_and] using interval_coverage (D := fun n => 2*D n) hA
  have hv : Magnitude.interval (fun n => 2*D n) (fun _ => P) = fun _ => ∅ := by
    ext n t
    simp [Magnitude.interval,h]
  rw [hv,load_empty]
  exact iff_of_false hf (fun hh => h hh.1)

theorem calls_short : Short calls := by
  apply short_of_bound
  intro d
  filter_upwards [eventually_ge_atTop (2^d)] with n hn
  exact (Nat.mul_le_mul_right _ (Nat.le_log_of_pow_le (by decide) hn)).trans
    (Nat.mul_div_le ..)

end Coherent.Quotients.Fusion

end QGCT.Masking
