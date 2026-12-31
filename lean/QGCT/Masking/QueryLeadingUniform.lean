module

public import QGCT.Masking.QueryLeadingOverhead

/-!
# Leading coefficients with logarithmic margins

For each target accuracy it suffices that s and 2^n/s both exceed
an appropriate fixed power of n. No boundedness condition on the
ratio of the two logarithms is needed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Leading.Interior

open Witness

variable {K p r s q P : ℕ} {X : Type*} [PseudoMetricSpace X] {a b : X}

theorem lower_cutoffs (hP : 0 < P) :
    ∀ᶠ K in atTop, ∀ p r s, Interior K p r s →
      Patterns (p+r) s (quota P p s 1) ∧ Sparse (p+r) s (quota P p s r) := by
  obtain ⟨A,hA⟩ := Interpolation.dense
  filter_upwards [spare A (precision P),interpolates hP (precision_pos P),
    eventually_ge_atTop 4,eventually_ge_atTop (precision P*24)] with K hh hi hk hu
  intro p r s h
  obtain ⟨j,hl,hp,hr,ha,ho⟩ := hh _ _ _ h
  have h₁ := hi _ _ _ h 1 (by decide) (h.band.pos.trans_le (Nat.le_add_right ..))
  have h₂ := hi _ _ _ h r h.band.rpos (Nat.le_add_left ..)
  have hw := (quota_limit hP h.band.rpos).trans (broad_capacity h.band.rpos hP h.upper)
  exact ⟨patterns hP h.band h₁ (h.free hk) (h.paid (by omega) hu),
    indicators hP h.band h₂ hA hw hl hp hr ha ho⟩

theorem cost_limit (hP : 0 < P) (h : Interior K p r s) (hk : 32*P ≤ K) :
    (p+15)*s ≤ (r-buffer p r)*limit P p s r := by
  have hr : buffer p r ≤ r := (buffer_le p r).trans h.wr
  apply surplus hP h.band.rpos hr rfl
  let q := limit P p s r
  have hh : r*q ≤ 2*(p*s) := by
    apply Nat.le_of_mul_le_mul_left _ hP
    apply ((limit_iff hP h.band.rpos).mp (le_refl q)).trans
    rw [← mul_assoc P]
    exact Nat.mul_le_mul_right _ (by omega)
  have hx : 4*P*buffer p r ≤ r :=
    (Nat.mul_le_mul (by omega) (buffer_le p r)).trans h.last
  have hs : r ≤ s := by have := h.size; omega
  have hp := hk.trans h.kp
  linarith only [Nat.mul_le_mul_right q hx,hh,Nat.mul_le_mul_left P hs,Nat.mul_le_mul_right s hp]

theorem resolves (hab : 0 < dist a b) (hP : 0 < P) (h : Interior K p r s) (hk : 32*P ≤ K) :
    Table.Resolving a b (Table.circuits (p+r) s) (limit P p s r) s := by
  apply resolution hab (by have := h.size; omega) h.lower h.upper ((buffer_le p r).trans h.wr)
  · exact broad_capacity h.band.rpos hP h.upper
  exact cost_limit hP h hk

theorem sharp (hP : 0 < P) :
    ∀ᶠ K in atTop, ∀ p r s, Interior K p r s →
      ∀ N, ∀ e : BitString (p+r) ≃ Fin N, Comparison e P s := by
  have hab := dist_pos.mpr (show (0:ℝ) ≠ 1 from zero_ne_one)
  filter_upwards [lower_cutoffs hP,eventually_ge_atTop (32*P)] with K hl hk
  intro p r s h N e
  obtain ⟨hc,hq⟩ := hl _ _ _ h
  have hv := h.size
  have hh := h.band.free (h.free (by omega))
  exact compare e hP ((show 15*P ≤ K by omega).trans h.kp) h.band.rpos (by omega) hc hq
    (classical_test e (by omega) h.lower h.upper
      ((Nat.mul_le_mul_right s (by omega : p+14 ≤ p+15)).trans_lt hh)) (resolves hab hP h hk)

theorem gram (hab : 0 < dist a b) (hP : 0 < P) :
    ∀ᶠ K in atTop, ∀ p r s, Interior K p r s →
      (∀ q, (P+1)*(r*q) ≤ P*(p*s) → ∀ F, Table.circuits (p+r) s ⊆ F →
        (matrix F q).rank = #(masks (p+r) q)) ∧
      Table.Resolving a b (Table.circuits (p+r) s) (limit P p s r) s := by
  filter_upwards [lower_cutoffs hP,eventually_ge_atTop (32*P)] with K hl hk
  intro p r s h
  exact ⟨fun _ hq _ hF => Entropy.saturated
    (((hl _ _ _ h).2.mono ((quota_iff h.band.rpos).mpr hq)).faces) hF,resolves hab hP h hk⟩

end Coherent.Leading.Interior

end QGCT.Masking
