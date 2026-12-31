module

public import QGCT.Masking.QueryMixedThreshold

/-!
# The effective schedule in terms of the observed precision

At a given order only one usable cycle count is needed. A critical
positive even count can be ignored for the positive statement when
another good count is available at sufficiently many orders.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Mixed

variable {U : Schedule} {j : ℕ} {b : ℝ}

def admitted (U : Schedule) (b : ℝ) (n : ℕ) :=
  {d | ∃ c ∈ U n d, 0 < c ∧ 2^(c+1) ≤ b^2}

def usable (U : Schedule) (b : ℝ) (n : ℕ) :=
  {d | ∃ c ∈ U n d, 0 < c ∧ (2^(c+1) < b^2 ∨ Odd c ∧ 2^(c+1) ≤ b^2)}

def high_capped (U : Schedule) (b : ℝ) :=
  ∃ D, PolynomiallyBounded D ∧ ∀ᶠ n in atTop, ∀ d, ∀ c ∈ U n d, 0 < c → b^2 < 2^(c+1) → d ≤ D n

theorem cutoff (b : ℝ) :
    ∃ j : ℕ, b^2 < 2^(j+2) ∧ ∀ c : ℕ, 0 < c → (c ≤ j ↔ 2^(c+1) ≤ b^2) := by
  have hh : ∃ i : ℕ, b^2 < 2^(i+2) := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (b^2) (by norm_num : (1:ℝ) < 2)
    exact ⟨i,hi.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  let j := Nat.find hh
  refine ⟨j,Nat.find_spec hh,fun c hc => ⟨fun hl => ?_,fun hl => ?_⟩⟩
  · have he := Nat.find_min hh (show c-1 < j by omega)
    rw [show c-1+2 = c+1 by omega] at he
    exact le_of_not_gt he
  by_contra! ht
  exact (Nat.find_spec hh).not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show j+2 ≤ c+1 by omega)).trans hl)

theorem need (hb : 0 < b) (hc : high_capped U b)
    (hp : Magnitude.Preserves (Reads U b) size ∨ Magnitude.Preserves (Reads U b) batchSize) :
    Magnitude.Enough (admitted U b) := by
  obtain ⟨j,hj,he⟩ := cutoff b
  have hh : admitted U b = Uses U j := by
    ext n d
    exact exists_congr fun c => and_congr_right fun _ => and_congr_right fun h => (he c h).symm
  rw [hh]
  apply required _ hb hj hp
  obtain ⟨D,hd,hD⟩ := hc
  refine ⟨D,hd,hD.mono fun n hn d c hu hl => hn d c hu (by omega) ?_⟩
  exact lt_of_not_ge (fun h => hl.not_ge ((he c (by omega)).mpr h))

theorem good_cut (b : ℝ) :
    ∃ j : ℕ, ∀ c : ℕ, 0 < c → (c ≤ j ↔ 2^(c+1) < b^2 ∨ Odd c ∧ 2^(c+1) ≤ b^2) := by
  let Q (c : ℕ) := 2^(c+1) < b^2 ∨ Odd c ∧ 2^(c+1) ≤ b^2
  have hh : ∃ i : ℕ, ¬ Q (i+1) := by
    obtain ⟨i,hi,_⟩ := cutoff b
    exact ⟨i,fun h => hi.not_ge (h.elim (fun h => h.le) And.right)⟩
  let j := Nat.find hh
  refine ⟨j,fun c hc => ⟨fun hl => ?_,fun hl => ?_⟩⟩
  · have he := not_not.mp (Nat.find_min hh (show c-1 < j by omega))
    rwa [Nat.sub_add_cancel hc] at he
  by_contra! ht
  apply Nat.find_spec hh
  change Q (j+1)
  rcases Nat.eq_or_lt_of_le (show j+1 ≤ c from ht) with h|h
  · rwa [h]
  exact Or.inl ((pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2)
    (show j+1+1 < c+1 by omega)).trans_le (hl.elim (fun h => h.le) And.right))

theorem enough (hb : 0 < b) (hu : Magnitude.Enough (usable U b)) : Cycles.Both (Reads U b) := by
  obtain ⟨j,he⟩ := good_cut b
  have hh : usable U b = Uses U j := by
    ext n d
    exact exists_congr fun c => and_congr_right fun _ => and_congr_right fun h => (he c h).symm
  rw [hh] at hu
  exact sufficient hb (fun c hc => (he c hc).mp) hu

theorem clean (hb : 0 < b) (hc : high_capped U b)
    (he : ∀ n d, ∀ c ∈ U n d, 0 < c → Even c → b^2 ≠ 2^(c+1)) :
    (Magnitude.Preserves (Reads U b) size ↔ Magnitude.Enough (admitted U b)) ∧
    (Magnitude.Preserves (Reads U b) batchSize ↔ Magnitude.Enough (admitted U b)) := by
  have hh : admitted U b = usable U b := by
    ext n d
    apply exists_congr
    intro c
    apply and_congr_right
    intro hu
    apply and_congr_right
    intro hp
    refine ⟨fun h => ?_,fun h => h.elim (fun ht => ht.le) And.right⟩
    rcases Nat.even_or_odd c with ho|ho
    · exact Or.inl (lt_of_le_of_ne h (he n d c hu hp ho).symm)
    exact Or.inr ⟨ho,h⟩
  have hi (hu : Magnitude.Enough (admitted U b)) := enough hb (hh ▸ hu)
  exact ⟨⟨fun h => need hb hc (.inl h),fun h => (hi h).1⟩,
    ⟨fun h => need hb hc (.inr h),fun h => (hi h).2⟩⟩

end Coherent.Mixed

end QGCT.Masking
