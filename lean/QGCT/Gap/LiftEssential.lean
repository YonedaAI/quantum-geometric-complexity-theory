module

public import QGCT.Gap.LiftExtension

/-!
# Every coordinate of the extension is essential

A balanced word exposes every coordinate equal to its tie value.
Three such words cover the entire domain of coordinates regardless
of the value or support of the embedded function.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {k r : ℕ}

theorem sensitive (hr : k+4 ≤ 2^r) (g : BooleanFunction k) (i : Fin (k+(r+3)))
    (z : Room k r) (h : score z = halfway r) (he : tie g z = z i) :
    embed r g (Function.update z i (!(z i))) ≠ embed r g z := by
  rw [center g h,he]
  let y := Function.update z i (!(z i))
  have hne : y ≠ z := fun e => by have := congrFun e i; simp [y] at this
  cases hi : z i
  · have hl : z < y := by
      refine lt_of_le_of_ne (fun j => ?_) hne.symm
      by_cases hj : j = i
      · subst j; simp [hi]
      simp [y,Function.update_of_ne hj]
    have ht := score_strict hr hl
    rw [h] at ht
    simpa [y,hi] using high g ht
  have hl : y < z := by
    refine lt_of_le_of_ne (fun j => ?_) hne
    by_cases hj : j = i
    · subst j; simp [hi]
    simp [y,Function.update_of_ne hj]
  have ht := score_strict hr hl
  rw [h] at ht
  simpa [y,hi] using low g ht

theorem weight_all (k : ℕ) : BitString.weight (fun _ : Fin k => true) = k := by
  simp [BitString.weight]

theorem essential (hk : 2 ≤ k) (hr : k+4 ≤ 2^r) (g : BooleanFunction k) :
    FourCube.UsesEveryBit (embed r g) := by
  intro i
  let x : BitString k := fun _ => true
  let z := pack x (fun _ : Fin r => false) true true true
  have hs : score z = halfway r := (packed_score hr ..).mpr (by rw [value_empty,weight_all]; rfl)
  have ht : tie g z = true := by simp [tie,z,med]
  induction i using Fin.addCases with
  | left i => exact ⟨z,sensitive hr g _ z hs (by rw [ht]; simp [z,pack,x])⟩
  | right i =>
    induction i using Fin.addCases with
    | right i =>
      refine ⟨z,sensitive hr g _ z hs ?_⟩
      rw [ht]
      fin_cases i <;> simp [z,pack]
    | left i =>
      obtain ⟨y,hy⟩ := value_range (by omega : 2 < 2^r)
      cases hi : y i
      · refine ⟨_,sensitive hr g _ (pack x y false false true) ((packed_score hr ..).mpr ?_) ?_⟩
        · rw [hy,weight_all]; rfl
        simp [tie,med,pack,flags,hi]
      refine ⟨_,sensitive hr g _ (pack (prefixOnes k (k-2)) y true true true)
        ((packed_score hr ..).mpr ?_) ?_⟩
      · rw [hy,prefix_weight (by omega)]
        simp
        omega
      simp [tie,med,pack,flags,hi]


end QGCT.Gap.Slices.Lift
