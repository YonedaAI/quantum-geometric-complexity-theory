module

public import QGCT.Gap.RowsOdd
public import QGCT.Gap.CutBoostSharp

/-!
# Controlling the sum of rounding losses uniformly in the block size

Only rounds near the midpoint can incur a rounding loss relative
to the ideal two-copy bound. The number of such rounds depends
on the batch size alone.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Rows

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics Hamilton Tour
open QGCT.Gap.Slices.Cut.Cover

variable {m k : ℕ} {C : Fin m → Fin k} {H S A : Finset (Fin m)}
  {u v i j a : Fin m} {g : Fin k} {t : Fin m → Fin m} {σ : Equiv.Perm (Fin m)}

variable {M : Mask m} {B : Finset (Fin m)} {z : Fin k → Fin m} {x : BitString (m*m)}
variable {q d b : ℕ} {r L : ℝ} {J : Finset (Fin k)}
variable {N : ℕ}

def zone (b q : ℕ) :=
  (range (2*q)).filter fun d => Nat.dist (2*q) (2*(2*q-d)) < b/2

theorem zone_size (b q : ℕ) : (zone b q).card ≤ b/2+1 := by
  let f := fun d => d+b/4-q
  have hh : Set.MapsTo f (zone b q) (range (b/2+1)) := by
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    have hh := mem_range.mp hd
    unfold Nat.dist at h
    apply mem_range.mpr
    unfold f
    omega
  have hi : Set.InjOn f (zone b q) := by
    intro d hd e he h'
    obtain ⟨hd,h₁⟩ := mem_filter.mp hd
    obtain ⟨he,h₂⟩ := mem_filter.mp he
    have hh := mem_range.mp hd
    have hv := mem_range.mp he
    unfold Nat.dist at h₁ h₂
    unfold f at h'
    omega
  simpa using card_le_card_of_injOn _ hh hi

def lossCap (b : ℕ) := (b/2+1)*tri (b/2)

theorem strip_sum (b q : ℕ) :
    (∑ d ∈ range (2*q), strip b (2*q) (2*q-d)) ≤ lossCap b := by
  have h : zone b q ⊆ range (2*q) := filter_subset _ _
  rw [← sum_subset h (by
    intro d hd hn
    have hh : b/2 ≤ Nat.dist (2*q) (2*(2*q-d)) :=
      le_of_not_gt (fun he => hn (mem_filter.mpr ⟨hd,he⟩))
    exact strip_zero hh)]
  apply le_trans (sum_le_sum (fun _ _ => strip_le _ _ _))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (zone_size b q)

theorem pay_sandwich (b q d : ℕ) :
    pay (2*b) q d ≤ b*pay 2 q d ∧
    b*pay 2 q d ≤ pay (2*b) q d + strip b (2*q) (2*q-d) := by
  have hu := boost_le (2*b) (2*q) (2*q-d)
  rw [show 2*b/2 = b by omega,show 2*b%2 = 0 by omega,Nat.zero_mul,add_zero] at hu
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr hu
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (even_strip b (2*q) (2*q-d))
  simp only [pay,boost_two,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

theorem pay_sum (b q : ℕ) :
    (∑ d ∈ range (2*q), pay (2*b) q d) ≤ b*(∑ d ∈ range (2*q), pay 2 q d) ∧
    b*(∑ d ∈ range (2*q), pay 2 q d) ≤
      (∑ d ∈ range (2*q), pay (2*b) q d) + lossCap b := by
  rw [mul_sum]
  refine ⟨sum_le_sum (fun d _ => (pay_sandwich b q d).1),?_⟩
  apply le_trans (sum_le_sum (fun d _ => (pay_sandwich b q d).2))
  rw [sum_add_distrib]
  exact add_le_add_right (by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr (strip_sum b q)) _

end QGCT.Gap.Slices.Cut.Rows
