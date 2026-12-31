module

public import QGCT.Frobenius.Table

/-!
# Orbit separation by the first missing minor

The comparison variety consists of all matrices carried on a bond
of size d. Left and right GL-actions are independent.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical
open QGCT.Spectral QGCT.Comparison QGCT.Periodic
open QGCT.Langlands.Arithmetic QGCT.TensorPricing QGCT.GeometricComplexity.Orbit

namespace QGCT.Frobenius


def low (d : ℕ) := {B : Matrix (Fin (d+1)) (Fin (d+1)) ℂ | Carries B d}

def benchmark (d : ℕ) := table frequency d (d+1)

theorem rank_benchmark (d : ℕ) : (benchmark d).rank = d := by
  have h : Data mass frequency :=
    ⟨fun j => (mass_pos j).le,normalized.summable,freq_nonneg,fun j => (freq_lt j).le⟩
  rw [benchmark,h.rank_eq,visible,card_image_of_injective _ ordered.injective,card_range,
    min_eq_right (Nat.le_succ _)]

theorem benchmark_mem (d : ℕ) : benchmark d ∈ low d :=
  (congrArg (Carries (benchmark d)) (rank_benchmark d)).mp (carries_rank (benchmark d))

def degrees {d : ℕ} (T : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) :=
  {n | ∃ p, Separates (low d) T p ∧ p.totalDegree = n}

structure Detects {d : ℕ} (T : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) : Prop where
  transmits : Carries T (d+1)
  lower : ¬Carries T d
  outside : T ∉ hull (low d)
  degree : IsLeast (degrees T) (d+1)
  price : ∀ {E : Type} [PseudoMetricSpace E] (x y : E),
    IsLeast {c | ∃ b, Carries T b ∧ c = dist x y * bits b} (dist x y * bits (d+1))

variable {d r : ℕ} {T : Matrix (Fin (d+1)) (Fin (d+1)) ℂ}

theorem detects_iff (h : Sharp T r) : Detects T ↔ r = d+1 := by
  constructor
  · intro ht
    exact le_antisymm ((h.carries _).mp ht.transmits)
      (Nat.lt_of_not_ge (fun he => ht.lower ((h.carries _).mpr he)))
  intro he
  subst r
  have hb : ∀ B ∈ low d, B.rank ≤ d := fun _ hB => Carries.lower hB
  refine ⟨(h.carries _).mpr le_rfl,fun hT => Nat.not_succ_le_self _ ((h.carries _).mp hT),
    h.outside.mpr (fun B hB => Nat.lt_succ_of_le (hb B hB)),?_,fun x y =>
    h.price (Nat.succ_pos _) x y⟩
  have he := h.equation (benchmark_mem d)
    (fun A hA => (hb A hA).trans_eq (rank_benchmark d).symm)
    (by rw [rank_benchmark]; exact Nat.lt_succ_self _)
  rwa [rank_benchmark] at he

end QGCT.Frobenius
