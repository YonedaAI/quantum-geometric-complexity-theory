module

public import QGCT.Gap.PeriodPrograms
public import QGCT.Gap.PeriodChain

/-!
# Affine periodicity of both finite Boolean optima

A single d is exact for both objectives and supplies a common
affine recurrence with a cutoff depending only on the number
of requested outputs. Every finite reserve has the same law.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

open Spectrum Slices.Cut

def onset (m : ℕ) := cutoff m (57*m/100) + radius m * radius m

theorem decrements (F : Family n) (H : ℕ) :
    Decrements (defect (outputs F)) (cutoff F.card H) (radius F.card) H :=
  ⟨defect_zero _,defect_subadd _,fun _ => peel⟩

theorem small_zero (F : Family n) :
    ∃ d, 0 < d ∧ d ≤ radius F.card ∧ defect (outputs F) d = 0 := by
  obtain ⟨d,hd,hb,he,hp⟩ := common F
  rw [pow_two] at hb
  exact ⟨d,hd,Nat.le_sqrt.mpr hb,(defect_exact F d 0).mpr ⟨he 0,hp⟩⟩

theorem recurrence {d : ℕ} (hd : 0 < d) (hb : d ≤ radius F.card)
    (hz : defect (outputs F) d = 0) (hn : onset F.card ≤ N) :
    defect (outputs F) (N+d) = defect (outputs F) N := by
  apply (decrements F (57*F.card/100)).periodic hd hz (defect_bound F _)
  have := Nat.mul_le_mul_right (radius F.card) hb
  unfold onset at hn
  omega

theorem affine_of_defect {S : Pool n} {d : ℕ}
    (hz : defect S d = 0) (h : defect S (N+d) = defect S N) :
    batchCost S (N+d) = batchCost S N + batchCost S d ∧
      payment S (N+d) = payment S N + payment S d := by
  have := payment_superadd S N d
  have := batchCost_subadd S N d
  have := defect_spec S d
  have := defect_spec S N
  have := defect_spec S (N+d)
  omega

theorem eventual (F : Family n) :
    ∃ d, 0 < d ∧ d^2 ≤ 3^F.card ∧
      (∀ R, ExactAt (outputs F) R d) ∧ Budgets (outputs F) d ∧
      ∀ N, onset F.card ≤ N →
        (∀ R, reserveCost (outputs F) R (N+d) =
          reserveCost (outputs F) R N + batchCost (outputs F) d) ∧
        payment (outputs F) (N+d) = payment (outputs F) N + payment (outputs F) d := by
  obtain ⟨d,hd,hb,hz⟩ := small_zero F
  refine ⟨d,hd,by rw [pow_two]; exact Nat.le_sqrt.mp hb,
    fun R => ((defect_exact F d R).mp hz).1,((defect_exact F d 0).mp hz).2,?_⟩
  intro N hN
  obtain ⟨hb,hp⟩ := affine_of_defect hz (recurrence hd hb hz hN)
  exact ⟨fun R => by simp only [Polarity.reserve_original,hb],hp⟩

theorem onset_bound (m : ℕ) :
    onset m ≤ 3^m * (57*m/100+1) + (8*m+1)*radius m := by
  have hl : radius m * radius m ≤ 3^m := Nat.sqrt_le _
  unfold onset cutoff
  rw [Nat.mul_succ]
  omega

end QGCT.Gap.Cover.Determinants
