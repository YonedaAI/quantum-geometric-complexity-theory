module

public import QGCT.Cuts.Cells

/-!
# Biased two-bit samples amplify every uneven pair
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

variable {X : Type*} [DecidableEq X] {U M B D : Finset X} {x : X}
variable {F : Finset (Finset X)} {v : Finset X → ℝ} {δ : ℝ}

def fair : Law Cell := Law.uniform _
def tilt (c : Cell) : Law Cell where
  wt a := if a = c then 2/7 else 5/21
  pos a := by split <;> norm_num
  total := by
    obtain ⟨a,b⟩ := c
    cases a <;> cases b <;> norm_num [Fintype.sum_prod_type,Fintype.sum_bool]

def fixed : Law Cell where
  wt a := if a.1 then 0 else 1/2
  pos a := by split <;> norm_num
  total := by norm_num [Fintype.sum_prod_type,Fintype.sum_bool]

omit [DecidableEq X] in
theorem fair_prod (U : Finset X) (p : X → Cell) :
    (4:ℝ)^U.card * ∏ y ∈ U, fair.wt (p y) = 1 := by
  have he (a : Cell) : fair.wt a = (4:ℝ)⁻¹ := by norm_num [fair,Law.uniform,Cell]
  simp [he]

theorem tilt_prod (U : Finset X) (p : X → Cell) (c : Cell) :
    (4:ℝ)^U.card * ∏ y ∈ U, (tilt c).wt (p y) =
      (8/7:ℝ)^(fiber U p c).card * (20/21:ℝ)^(U.card - (fiber U p c).card) := by
  let F := fiber U p c
  have hf : F ⊆ U := filter_subset _ _
  rw [← prod_const,← prod_mul_distrib]
  rw [← prod_sdiff hf,mul_comm]
  have hh : (∏ y ∈ F, 4 * (tilt c).wt (p y)) = (8/7:ℝ)^F.card := by
    rw [← prod_const]
    exact prod_congr rfl fun y hy => by norm_num [tilt,(mem_filter.mp hy).2]
  rw [hh]
  change _ = (8/7:ℝ)^F.card * (20/21:ℝ)^(U.card - F.card)
  rw [← card_sdiff_of_subset hf,← prod_const (s := U \ F)]
  congr 1
  apply prod_congr rfl
  intro y hy
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hy
  have he : p y ≠ c := fun h => hn (mem_filter.mpr ⟨hu,h⟩)
  norm_num [tilt,he]

theorem tilt_gain {C : ℝ} (hC : Gain C) (U : Finset X) (p : X → Cell) (hn : ¬ Balanced U p) :
    ∃ c : Cell, (U.card:ℝ)^3 ≤ C * ((4:ℝ)^U.card * ∏ y ∈ U, (tilt c).wt (p y)) := by
  unfold Balanced at hn
  push Not at hn
  obtain ⟨c,hc⟩ := hn
  refine ⟨c,?_⟩
  rw [tilt_prod]
  exact (hC.2 U.card).trans (mul_le_mul_of_nonneg_left
    (cell_gain hc (card_filter_le _ _)) hC.pos.le)

end QGCT.Cuts
