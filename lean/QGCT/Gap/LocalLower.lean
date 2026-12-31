module

public import QGCT.Gap.LocalPrice

/-!
# Paying for local sensitivity in addition to inversion complexity

The binary price contributes half the number of essential coordinates
plus the mean of max(0,sensitivity−1), provided at least three input
coordinates are essential. Its entire integer contribution at any
batch size can be added to the exact inversion cost.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.LocalCoverage

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {n d N h : ℕ} {f : BooleanFunction n} {S : Pool n}

def sensitivity (x : BitString n) (f : BooleanFunction n) :=
  (univ.filter (changes x f)).card

theorem sensitivity_le (hf : f ∈ S) (x : BitString n) :
    sensitivity x f - 1 ≤ localCount x S := by
  have he : univ.filter (changes x f) = support (star x f) := by
    ext i
    simp [uses_star]
  rw [sensitivity,he]
  exact support_le (Set.mem_image_of_mem _ hf)

theorem region_lower (hf : f ∈ S) {r : ℕ} (h : r ≤ (support f).card) :
    (support f).card ≤ (region r S).card :=
  card_le_card (fun _ hi => mem_region.mpr ⟨f,hf,h,mem_support.mp hi⟩)

theorem units_lower (hf : f ∈ S) (ht : 3 ≤ (support f).card) :
    4*(support f).card*2^n + 8*∑ x, (sensitivity x f-1) ≤ units S := by
  unfold units
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_right
    have hu := region_lower hf ht
    have hv := region_lower hf (by omega : 2 ≤ (support f).card)
    omega
  exact Nat.mul_le_mul_left _ (sum_le_sum (fun x _ => sensitivity_le hf x))

theorem price_lower (heq : decrease (panel S) = h) :
    (units S:ℝ)/scale n + (level h + (excess h:ℝ)/slots h) ≤ maximumPrice S := by
  obtain ⟨p,hp,he⟩ := capped_certificate heq
  apply le_trans _ (price_le_maximum (joint hp) (Nat.mul_pos (scale_pos n) (slots_pos h)) S)
  change _ ≤ (((units S * slots h + p.value S * scale n : ℕ):ℝ) /
    ((scale n * slots h : ℕ):ℝ))
  rw [he]
  push_cast
  have hb : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have ht : (0:ℝ) < slots h := by exact_mod_cast slots_pos h
  apply le_of_eq
  field_simp

theorem batch_lower (hd : d*scale n ≤ N*units S) :
    d + inversionCost S N ≤ batchCost S N := by
  let h := decrease (panel S)
  obtain ⟨p,hp,he⟩ := capped_certificate (S := S) (h := h) rfl
  have hu := price_le_batch (joint hp) (Nat.mul_pos (scale_pos n) (slots_pos h)) S N
  change N*(units S * slots h + p.value S * scale n) ≤ _ at hu
  rw [he] at hu
  have hh : d*slots h + N*(level h*slots h + excess h) ≤ batchCost S N * slots h := by
    apply Nat.le_of_mul_le_mul_right _ (scale_pos n)
    linarith only [hu,Nat.mul_le_mul_right (slots h) hd]
  have hm : d + N*level h ≤ batchCost S N := by
    apply Nat.le_of_mul_le_mul_right _ (slots_pos h)
    linarith only [hh,Nat.zero_le (N*excess h)]
  apply le_trans (Nat.add_le_add_left (sharp_batch_upper (h := h) (N := N)
    (q := batchCost S N - (d + N*level h)) rfl ?_) _) (by omega)
  rw [Nat.sub_mul]
  apply Nat.le_sub_of_add_le
  linarith only [hh]

theorem simultaneous (hf : f ∈ S) (ht : 3 ≤ (support f).card)
    (hd : d*scale n ≤ N*(4*(support f).card*2^n + 8*∑ x, (sensitivity x f-1))) :
    d + inversionCost S N ≤ batchCost S N :=
  batch_lower (hd.trans (Nat.mul_le_mul_left _ (units_lower hf ht)))

end QGCT.Gap.Slices.LocalCoverage
