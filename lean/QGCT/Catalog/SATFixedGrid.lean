module

public import QGCT.Catalog.SATFixedPrefix

/-!
# Exact divergence with a single resource-bounded implementation

The unrestricted uniform question asks for divergence at every fixed
polynomial degree. Slower than quadratic scales already force true
divergence on the fixed SAT language, even if failure of domination
occurs only along a sparse subsequence.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing

namespace UniformCost

variable {L A : Set (List Bool)} {ρ σ : ℕ → ℕ}

open Filter

variable (K : Type*) [Field K]

def grid (L : Set (List Bool)) (ρ : ℕ → ℕ) (m : ℕ) :
    Matrix (Fin (m+1)) (Fin (m+1)) K :=
  .of fun i j => if Hits L ρ i.val j.val then 1 else 0

def Diverges (L : Set (List Bool)) (ρ : ℕ → ℕ) :=
  Tendsto (fun m => (grid K L ρ m).rank) atTop atTop

theorem grid_eq (L : Set (List Bool)) (ρ : ℕ → ℕ) (m : ℕ) :
    grid K L ρ m = staircase K (least L ρ) m := by
  ext i j
  simp only [grid,staircase,Matrix.of_apply,least_le]

theorem divergence_iff :
    Diverges K L ρ ↔ ¬ (L ∈ P encBits ∧ Fixed L ρ) := by
  unfold Diverges
  simp_rw [grid_eq]
  rw [stair_iff,bounded]

theorem degree (d : ℕ) :
    Diverges K L (· ^ d) ↔ ¬ Fixed L (· ^ d) := by
  rw [divergence_iff]
  exact not_congr ⟨And.right,fun h => ⟨polynomial.mpr ⟨d,h⟩,h⟩⟩

theorem all_degrees (L : Set (List Bool)) :
    L ∉ P encBits ↔ ∀ d : ℕ, Diverges K L (· ^ d) := by
  simp only [degree,polynomial,not_exists]

theorem fixed_sat :
    YonedaAI.UniformGoal ↔ ∀ d : ℕ, Diverges K sat.language (· ^ d) := by
  exact uniform_sat.trans (all_degrees K sat.language)

theorem under_quadratic (hρ : ¬ Quadratic ρ) :
    Diverges K sat.language ρ :=
  (divergence_iff K).mpr (fun h => hρ h.2.required)

theorem any_unbounded_divisor {w : ℕ → ℕ} (h : ∀ b, ∃ n, b < w n) :
    Diverges K sat.language (reduced w) := by
  apply under_quadratic
  rintro hq
  obtain ⟨b,hb⟩ := (reduced_iff w).mp hq
  obtain ⟨n,hn⟩ := h b
  exact hn.not_ge (hb n)

theorem linear : Diverges K sat.language id := by
  apply under_quadratic
  rintro ⟨b,hb⟩
  have hh := hb (2*b+2)
  simp only [id] at hh
  nlinarith

theorem fixed_dominates_local (H : Split.Diverges K ρ) :
    Diverges K sat.language ρ := by
  rcases (Split.divergence_iff K ρ).mp H with h|h
  · exact (divergence_iff K).mpr (fun he => uniform_sat.mp h he.1)
  exact under_quadratic K h

theorem degree_hierarchy {a b : ℕ} (hab : a ≤ b)
    (h : Diverges K L (· ^ b)) : Diverges K L (· ^ a) := by
  rw [degree] at h ⊢
  intro he
  apply h
  apply he.change (D := 1)
  intro n
  rw [one_mul]
  rcases n with _|n
  · cases a <;> simp
  exact (Nat.pow_le_pow_right (Nat.succ_pos _) hab).trans (Nat.le_succ _)

end UniformCost

end QGCT.Catalog.Split
