module

public import QGCT.Spectral.Hankel

/-!
# A fixed geometric distribution and uniform truncation error
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset Filter
open scoped Classical Topology

namespace QGCT.Spectral

def mass (j : ℕ) : ℝ := (1/2 : ℝ) ^ (j+1)
def cut (M j : ℕ) : ℝ := if j < M then mass j else 0

theorem mass_pos (j : ℕ) : 0 < mass j := by unfold mass; positivity

theorem normalized : HasSum mass 1 := by
  have h := (hasSum_geometric_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num)
    (by norm_num)).mul_right (1/2)
  rw [show (1 - (1/2 : ℝ))⁻¹ * (1/2) = 1 by norm_num] at h
  exact h.congr_fun fun j => by rw [mass,pow_succ]

theorem tail (M : ℕ) : HasSum (fun j => mass (j+M)) ((1/2 : ℝ)^M) := by
  have h := normalized.mul_right ((1/2 : ℝ)^M)
  rw [one_mul] at h
  exact h.congr_fun fun j => by rw [mass,mass,show j+M+1=j+1+M by omega,pow_add]

theorem cut_eq (a : ℕ → ℝ) (n M : ℕ) :
    moment (cut M) a n = ∑ j ∈ range M, mass j * a j ^ n := by
  unfold moment
  rw [tsum_eq_sum (s := range M)]
  · exact sum_congr rfl fun j hj => by simp [cut, mem_range.mp hj]
  · intro j hj; simp [cut,mt mem_range.mpr hj]

variable {a : ℕ → ℝ}

theorem Data.truncate (h : Data mass a) (M : ℕ) : Data (cut M) a :=
  ⟨fun j => by unfold cut; split; exact h.pos _; exact le_rfl,
    Summable.of_nonneg_of_le
      (fun j => by unfold cut; split; exact h.pos _; exact le_rfl)
      (fun j => by unfold cut; split; exact le_rfl; exact h.pos _) h.finite,
    h.lower,h.upper⟩

theorem Data.error (h : Data mass a) (M n : ℕ) :
    moment mass a n - moment (cut M) a n ∈ Set.Icc 0 ((1/2 : ℝ)^M) := by
  rw [cut_eq,← ((hasSum_nat_add_iff' M).mpr (h.has n)).tsum_eq]
  constructor
  · exact tsum_nonneg fun j => mul_nonneg (h.pos _) (pow_nonneg (h.lower _) _)
  rw [← (tail M).tsum_eq]
  exact Summable.tsum_le_tsum (fun j => mul_le_of_le_one_right (h.pos _)
    (pow_le_one₀ (h.lower _) (h.upper _))) ((hasSum_nat_add_iff' M).mpr (h.has n)).summable
    (tail M).summable

theorem Data.witness (h : Data mass a) {d : ℕ} {z : Fin d → ℝ}
    (hz : Function.Injective z) (hp : ∀ r, ∃ j, a j = z r) :
    (hankel mass a d).PosDef ∧ ∀ᶠ M in atTop, (hankel (cut M) a d).PosDef := by
  choose j hj using hp
  refine ⟨h.positive hz (fun r => ⟨j r,hj r,mass_pos _⟩),?_⟩
  have hall : ∀ᶠ M in atTop, ∀ r, j r < M := eventually_all.mpr fun r => eventually_gt_atTop _
  filter_upwards [hall] with M hM
  exact (h.truncate M).positive hz fun r => ⟨j r,hj r,by simpa [cut,hM] using mass_pos (j r)⟩

end QGCT.Spectral
