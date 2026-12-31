module

public import QGCT.Interference.Trials
public import QGCT.Prefix.Single
public import QGCT.Prefix.Networks

/-!
# Panels of repeated unitary measurements without a discrete threshold
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

open Filter Matrix Interference

def photo (k n : ℕ) : Panel n :=
  .of fun i j => hit (exam D i.val j.val) k

theorem photo_mem (k n : ℕ) (i j : Fin (n+1)) :
    photo D k n i j ∈ Set.Icc (0:ℝ) 1 := hit_mem _ _

theorem photo_accurate (k n : ℕ) :
    Accurate (1 / ((k:ℝ)+1)) (grid D n n ℝ) (photo D k n) := by
  intro i j
  rw [grid,photo,of_apply,of_apply]
  have h : Valid (exam D i.val j.val) ↔ Fits D i.val j.val :=
    (validity _).symm.trans (decision D i.val j.val)
  by_cases he : Fits D i.val j.val
  · rw [ite_eq_left he,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hit_mem _ _).2)]
    exact hit_valid _ _ (h.mpr he)
  rw [ite_eq_right he,hit_invalid _ _ (mt h.mp he),sub_zero,abs_zero]
  positivity

theorem fading {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n in atTop, Accurate ε (grid D n n ℝ) (photo D n n) := by
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e] with n hn i j
  exact (photo_accurate D n n i j).trans hn

theorem photo_flat {ε : ℝ} (e : 1/2 ≤ ε) (k n : ℕ) :
    Accurate ε (photo D k n) (flat n) := by
  intro i j
  change |1/2*1 - _| ≤ ε
  rw [abs_le]
  obtain ⟨hl,hu⟩ := photo_mem D k n i j
  constructor <;> linarith

theorem join_accuracy {ε δ η : ℝ} {n : ℕ} {A B C : Panel n}
    (h₁ : Accurate δ A B) (h₂ : Accurate ε B C) (h : ε + δ ≤ η) :
    Accurate η A C := by
  intro i j
  exact (abs_sub_le (C i j) (B i j) (A i j)).trans
    ((add_le_add (h₂ i j) (h₁ i j)).trans h)
end QGCT.Prefix
