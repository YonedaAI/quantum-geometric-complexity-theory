module

public import QGCT.Lacunary.Prefixes

/-!
# Algebraic independence of the recurring filtered sums
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset Filter Topology MvPolynomial

open QGCT.Spectral QGCT.Comparison QGCT.Torsion
namespace QGCT.Lacunary

variable {ι : Type*} {d : ι → ℕ} {z : ℕ → ℕ}

def triangular (hd : Function.Injective d) : Directions ι where
  degree := d
  distinct := hd
  row i j := step (d i) (d j)
  diag i := (div_pos (Torsion.positive le_rfl) (by norm_num : (0:ℝ) < 2)).ne'
  lower i j h := by rw [step,vanishes h,zero_div]

theorem independent (M : ℕ) (hd : Function.Injective d) (hz : ∀ j, z j ≤ j)
    (ht : ∀ i, ∃ᶠ n in atTop, z n = d i) :
    AlgebraicIndependent ℚ (fun i => response M z (d i)) := by
  let y := fun n i => prefixValue M z n (d i)
  refine (triangular hd).full ?_
  intro p hp i
  have h : ∀ᶠ n in atTop, aeval (y n) p = 0 :=
    eventual_root (w := y) (fun i => moderate_prefix M z hz (d i))
      (fun i => fast_prefix M z (d i)) (fun n i => prefix_bound M z n (d i)) hp
  have h' : ∀ᶠ n in atTop, aeval (y (n+1)) p = 0 := (tendsto_add_atTop_nat 1).eventually h
  refine ⟨y,base M,tendsto_pi_nhds.mpr (fun i => (response_sum M z (d i)).tendsto_sum_nat),
    base_zero M,?_⟩
  refine ((ht i).and_eventually (h.and h')).mono fun n he => ?_
  have heq : y n + base M n • (triangular hd).row i = y (n+1) := by
    ext j
    simp [y,prefixValue,sum_range_succ,he.1,triangular]
  rw [heq]
  exact ⟨(base_pos _ _).ne',he.2⟩

end QGCT.Lacunary
