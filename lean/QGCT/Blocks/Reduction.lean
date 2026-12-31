module

public import QGCT.Blocks.Action

/-!
# Normal forms with no loss of word length
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

open QGCT.Torsion Module

namespace QGCT.Blocks

variable {x : ℕ → ℝ} (h : ∀ i, |x i| < 1)
include h

theorem act {k L : ℕ} {r : Fin 4} (b : Bool) (hk : 4*k+r.val < 2*L+1) :
    spins x b * coordinate x k r ∈ initial x (2*(L+1)+1) := by
  cases b
  · change J * coordinate x k r ∈ _
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl|rfl|rfl|rfl <;> simp only [J0,J1,J2,J3] <;> apply coord_mem <;> simp at hk ⊢ <;> omega
  change B x * coordinate x k r ∈ _
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl|rfl|rfl|rfl
  · rw [B0]
    apply coord_mem
    simp at hk ⊢
    omega
  · rw [B1]
    apply Submodule.sub_mem
    · apply Submodule.smul_mem
      apply coord_mem
      simp at hk ⊢
      omega
    apply coord_mem
    simp at hk ⊢
    omega
  · rw [B2 x k h]
    apply coord_mem
    simp at hk ⊢
    omega
  · rw [B3 x k h]
    apply Submodule.sub_mem
    · apply Submodule.smul_mem
      apply coord_mem
      simp at hk ⊢
      omega
    apply coord_mem
    simp at hk ⊢
    omega

theorem push {L : ℕ} {A : Chain} (b : Bool) (ha : A ∈ initial x (2*L+1)) :
    spins x b * A ∈ initial x (2*(L+1)+1) := by
  unfold initial at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact act h b (by dsimp; omega)
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add (spins x _)]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha

theorem normal (w : List Bool) : product (spins x) w ∈ initial x (2*w.length+1) := by
  induction w with
  | nil =>
    have hh := coord_mem x (k := 0) (r := 0) (N := 1) (by decide)
    rw [axis0,pow_zero] at hh
    exact hh
  | cons b w ih => exact push h b ih

theorem reduction (L : ℕ) : words (spins x) L = initial x (2*L+1) := by
  apply le_antisymm _ (affordable_space x L)
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  exact nested x (by omega : 2*w.length+1 ≤ 2*L+1) (normal h w)

theorem clock_reduction (L : ℕ) : words (clocks x) L = initial x (2*L+1) := by
  rw [same_words,reduction h]

theorem clock_bound (L : ℕ) : size (clocks x) L ≤ 2*L+1 := by
  rw [size,clock_reduction h]
  exact initial_le _ _

end QGCT.Blocks
