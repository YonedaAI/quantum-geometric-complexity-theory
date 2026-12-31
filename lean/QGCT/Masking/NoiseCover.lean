module

public import QGCT.Masking.NoiseUnrestricted

/-!
# A translate with few errors from overlaps on all small sets

For arbitrary reference and target, every ordered tuple lies inside
some matching set of two translated rows. Counting this cover by at
most 2^(2n) row pairs gives an explicit bound on the smallest number
of truth-table edits after a translation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {n d : ℕ} {f g : BooleanFunction n}

theorem Common.symm (h : Common f g d) : Common g f d := by
  intro m hm xs
  obtain ⟨a,b,he⟩ := h m hm xs
  exact ⟨b,a,fun i => (he i).symm⟩

theorem Common.cover (h : Common f g d) :
    ∃ v, (2^n)^d ≤ 2^(2*n) * (2^n - edits f (translates g v))^d := by
  let s := fun v x => if f x ≠ translates g v x then (0:ℤ) else 1
  have he (v) : ∑ x, s v x = (2:ℤ)^n - edits f (translates g v) := by
    have hx (x) : s v x = 1 - (if f x ≠ translates g v x then 1 else 0) := by
      unfold s
      split <;> simp
    rw [sum_congr rfl (fun x _ => hx x),sum_sub_distrib,sum_boole]
    simp [BitString,edits]
  have ht (xs : Fin d → BitString n) :
      1 ≤ ∑ v, ∑ a, experiment (s v) xs a := by
    obtain ⟨a,b,hu⟩ := h d le_rfl xs
    have hm (i) : f (shift a (xs i)) = translates g (shift b a) (shift a (xs i)) := by
      rw [hu,translates,← shift_assoc,shift_twice]
    have hx : experiment (s (shift b a)) xs a = 1 := by simp [experiment,s,hm]
    have hn (v c) : 0 ≤ experiment (s v) xs c := by
      apply prod_nonneg
      intro i _
      unfold s
      split <;> simp
    rw [← hx]
    exact (single_le_sum (f := experiment (s (shift b a)) xs) (fun c _ => hn _ c) (mem_univ a)).trans
      (single_le_sum (f := fun v => ∑ c, experiment (s v) xs c)
        (fun v _ => sum_nonneg fun c _ => hn v c) (mem_univ (shift b a)))
  have hh := sum_le_sum (s := univ) (fun xs _ => ht xs)
  rw [sum_comm] at hh
  simp only [experiment_average,he] at hh
  obtain ⟨v,_,hv⟩ := exists_min_image univ (fun v => edits f (translates g v)) univ_nonempty
  have hl : ((2:ℤ)^n)^d ≤ 2^(2*n) * (2^n - edits f (translates g v))^d := by
    have hc (w) (hw : w ∈ univ) : (2:ℤ)^n * (2^n - edits f (translates g w))^d ≤
        (2:ℤ)^n * (2^n - edits f (translates g v))^d := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀
      · exact sub_nonneg.mpr (by exact_mod_cast edits_le f (translates g w))
      exact sub_le_sub_left (by exact_mod_cast hv w hw) _
    have hu := hh.trans (sum_le_sum hc)
    simpa [BitString,two_mul,pow_add,mul_assoc] using hu
  refine ⟨v,?_⟩
  apply Int.ofNat_le.mp
  push_cast
  rw [Int.ofNat_sub (edits_le _ _)]
  push_cast
  exact hl

theorem Common.few_edits (h : Common f g d) :
    ∃ v, d * edits f (translates g v) ≤ 2 * (2*n+1) * 2^n := by
  obtain ⟨v,hv⟩ := h.cover
  let m := edits f (translates g v)
  have hm : m ≤ 2^n := edits_le _ _
  have hp : (m:ℝ) ≤ 2^n := by exact_mod_cast hm
  let p := ((2:ℝ)^n - m) / 2^n
  have h₁ : 0 ≤ p := div_nonneg (by linarith) (by positivity)
  have h₂ : p ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  have h₃ : 1 ≤ (2:ℝ)^(2*n) * p^d := by
    unfold p
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
    have hh := Nat.cast_le (α := ℝ) |>.mpr hv
    push_cast [Nat.cast_sub (edits_le f (translates g v))] at hh
    exact hh
  have ht := survival_pow h₁ h₂ h₃
  have hx : 1 - p = m / (2:ℝ)^n := by
    unfold p
    rw [sub_div,div_self (by positivity)]
    ring
  rw [hx,← mul_div_assoc,div_le_iff₀ (by positivity)] at ht
  exact ⟨v,by exact_mod_cast ht⟩

end Noise

end QGCT.Masking
