module

public import QGCT.Gap.DenPaint

/-!
# An exponential price budget with ordinary exact computation

For a linear number of three-input disjunctions, every
batch size is optimal without any savings. The least gate
budget that certifies the optimum nevertheless grows
exponentially in the number of inputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {k b : ℕ}

theorem per_stage (i : Fin k) :
    (∑ j : Fin 8, ∑ c : Color, if (graph k).allowed (i,j) c then 1 else 0 : ℕ) =
      if i.val = 0 then 16 else 17 := by
  rw [sum8]
  by_cases h : i.val = 0 <;> simp only [Color,Fin.sum_univ_succ] <;> simp [graph,list,h]

theorem request_size (k : ℕ) : (graph k).family.card = 17*k - 1 := by
  rw [Graph.family_eq,card_image_of_injective _ (graph k).request_injective,
    card_filter,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp_rw [per_stage]
  cases k with
  | zero => simp
  | succ k => simp [Fin.sum_univ_succ]; omega

theorem maximum (k : ℕ) : maximumPrice (outputs (graph k).family) = (graph k).size :=
  (graph k).maximum (by positivity) ((feasible k (2^k)).mpr (dvd_refl _))

theorem ordinary (k : ℕ) : poolCost (outputs (graph k).family) = (graph k).size :=
  (graph k).ordinary (maximum k)

theorem reserve (k R N : ℕ) :
    Slices.Cut.reserveCost (outputs (graph k).family) R N = N * (graph k).size :=
  (graph k).reserve (maximum k) R N

theorem budget (k : ℕ) (hb : 0 < b) :
    (∃ p : SubmodPrice (Size k) b, (p.value (outputs (graph k).family):ℝ)/b =
      maximumPrice (outputs (graph k).family)) ↔ 2^k ∣ b :=
  ((graph k).budget (maximum k) hb).trans (feasible k b)

theorem exponential (k : ℕ) :
    ∃ F : Family (7*k+4), Nat.card (outputs F) = 17*k - 1 ∧
      poolCost (outputs F) = F.card + 8*k ∧
      maximumPrice (outputs F) = poolCost (outputs F) ∧
      (∀ R N : ℕ, Slices.Cut.reserveCost (outputs F) R N = N * poolCost (outputs F)) ∧
      ∀ b : ℕ, 0 < b →
        ((∃ p : SubmodPrice (7*k+4) b, (p.value (outputs F):ℝ)/b = maximumPrice (outputs F)) ↔
          2^k ∣ b) := by
  refine ⟨(graph k).family,?_,?_,?_,?_,fun _ => budget k⟩
  · rw [Chain.outputs_size,request_size]
  · rw [ordinary,graph_size]
  · rw [ordinary,maximum]
  intro R N
  rw [ordinary,reserve]

end QGCT.Gap.Cover.Separate.Lists.Dyadic
