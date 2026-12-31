module

public import QGCT.Prefix.Noise

/-!
# Uniform divergence of approximate ranks up to the exact endpoint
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

open Filter Matrix
variable {ε : ℝ}

abbrev Panel (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ

def Survives (ε : ℝ) :=
  ∀ b : ℕ, ∀ᶠ n in atTop, ∀ A : Panel n, Accurate ε (grid D n n ℝ) A → b ≤ A.rank

theorem pressure (h : D.language ∉ P encBits) (e : 0 ≤ ε) (he : ε < 1/2) :
    Survives D ε := by
  intro b
  have ht : Tendsto (fun i => ((seen D i i).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((unbounded_counts D).mpr h)
  have hp : 1 ≤ (3 : ℝ) / (1 - 2*ε) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  filter_upwards [ht.eventually (eventually_gt_atTop ((3/(1-2*ε))^b))] with n hn A ha
  by_contra! hlt
  exact hn.not_ge ((approximate_rank D n n e he ha).trans (pow_le_pow_right₀ hp hlt.le))

def flat (n : ℕ) : Panel n := vecMulVec (fun _ => 1/2) (fun _ => 1)
theorem flat_rank (n : ℕ) : (flat n).rank ≤ 1 := rank_vecMulVec_le _ _

theorem flat_accurate (he : 1/2 ≤ ε) (n : ℕ) :
    Accurate ε (grid D n n ℝ) (flat n) := by
  intro i j
  change |1/2*1 - _| ≤ ε
  rcases binary D n n i j with h|h <;> rw [h,abs_le] <;> constructor <;> linarith

theorem sharp (e : 0 ≤ ε) :
    Survives D ε ↔ D.language ∉ P encBits ∧ ε < 1/2 := by
  constructor
  · intro h
    constructor
    · apply (rank_limit D ℝ).mp
      rw [tendsto_atTop]
      intro b
      filter_upwards [h b] with n hn
      exact hn _ (exact_accurate e _)
    by_contra! he
    obtain ⟨n,hn⟩ := (h 2).exists
    exact (show ¬ (2:ℕ) ≤ 1 by decide) ((hn _ (flat_accurate D he n)).trans (flat_rank n))
  rintro ⟨h,he⟩
  exact pressure D h e he

theorem sharp_sat (e : 0 ≤ ε) : Survives sat ε ↔ YonedaAI.UniformGoal ∧ ε < 1/2 := by
  rw [sharp _ e,uniform_sat]
end QGCT.Prefix
