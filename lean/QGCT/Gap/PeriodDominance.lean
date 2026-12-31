module

public import QGCT.Gap.PeriodGenerators

/-!
# Finite tests against arbitrary Boolean pools

The size of the comparison window depends only on the
triple family. The other pool may have arbitrary arity and
arbitrary Boolean outputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

open Spectrum Slices.Cut

def batchWindow (m : ℕ) := cutoff m ((8*m+26)/27)
def priceWindow (m : ℕ) := cutoff m ((27*m+99)/100)
def defectWindow (m : ℕ) := cutoff m (57*m/100)

theorem batch_compare (F : Family n) (S : Pool m) (R : ℕ) :
    (∀ N, batchCost S N ≤ reserveCost (outputs F) R N) ↔
      ∀ N ≤ batchWindow F.card, batchCost S N ≤ reserveCost (outputs F) R N := by
  let g (N : ℕ) := (batchCost S N:ℝ) - N * maximumPrice (outputs F)
  have hg (a b) : g (a+b) ≤ g a + g b := by
    have hs : (batchCost S (a+b):ℝ) ≤ batchCost S a + batchCost S b := by
      exact_mod_cast batchCost_subadd S a b
    unfold g
    rw [Nat.cast_add,add_mul]
    linarith
  simpa only [g,excess,sub_le_sub_iff_right,Nat.cast_le,Polarity.reserve_original,batchWindow]
    using (excess_control F).compare hg (excess_bound F)

theorem price_compare (F : Family n) (S : Pool m) :
    (∀ N, payment (outputs F) N ≤ payment S N) ↔
      ∀ N ≤ priceWindow F.card, payment (outputs F) N ≤ payment S N := by
  let g (N : ℕ) := N * maximumPrice (outputs F) - (payment S N:ℝ)
  have hg (a b) : g (a+b) ≤ g a + g b := by
    have hs : (payment S a:ℝ) + payment S b ≤ payment S (a+b) := by
      exact_mod_cast payment_superadd S a b
    unfold g
    rw [Nat.cast_add,add_mul]
    linarith
  simpa only [g,shortfall,sub_le_sub_iff_left,Nat.cast_le,priceWindow]
    using (shortfall_control F).compare hg (shortfall_bound F)

theorem defect_compare (F : Family n) (S : Pool m) :
    (∀ N, defect S N ≤ defect (outputs F) N) ↔
      ∀ N ≤ defectWindow F.card, defect S N ≤ defect (outputs F) N := by
  have hg (a b) : (defect S (a+b):ℝ) ≤ defect S a + defect S b := by
    exact_mod_cast defect_subadd S a b
  have hf (N) : (defect (outputs F) N:ℝ) ≤ (57*F.card/100:ℕ) :=
    Nat.cast_le.mpr (defect_bound F N)
  simpa only [Nat.cast_le,defectWindow] using
    (defect_control F).compare (g:=fun N => (defect S N:ℝ)) hg hf

theorem generated_compare {U W : ℕ → Prop} {T : ℕ}
    (hu : ∀ N, U N ↔ generated U T N) (hw : Law W) :
    (∀ N, U N → W N) ↔ ∀ N ≤ T, U N → W N := by
  refine ⟨fun h N _ => h N,fun h N hn => ?_⟩
  obtain ⟨L,rfl,hL⟩ := (hu N).mp hn
  clear hn
  induction L with
  | nil => exact hw.zero
  | cons d L ih =>
    have hd := hL d (by simp)
    exact hw.add (h d hd.1 hd.2) (ih (fun i hi => hL i (List.mem_cons_of_mem _ hi)))

theorem batch_inclusion (F : Family n) (R : ℕ) (S : Pool m) :
    (∀ N, ExactAt (outputs F) R N → BatchSizes S N) ↔
      ∀ N ≤ window F.card, ExactAt (outputs F) R N → BatchSizes S N :=
  generated_compare (batch_generators F R) (batch_law S)

theorem price_inclusion (F : Family n) (S : Pool m) :
    (∀ N, Budgets (outputs F) N → Budgets S N) ↔
      ∀ N ≤ window F.card, Budgets (outputs F) N → Budgets S N :=
  generated_compare (price_generators F) (price_law S)

end QGCT.Gap.Cover.Determinants
