module

public import QGCT.Gap.TupleSquareRaw

/-!
# Lower bounds on losing available helpers

When all terminal labels are retained, removing t helpers
from a pool with at most r helpers saves at least t² in raw
score. This pays for truncating an oversized union.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Square

open Terminal renaming count → tally

variable {E H U V W : Pool n} {x y z : BooleanFunction n} {r a c : ℕ}
  {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}

variable {f : Code n → BooleanFunction n}


theorem marginal (f : Code n → BooleanFunction n)
    (h : U ⊆ V) (ht : E ∩ V ⊆ U) (hv : tally H V ≤ r) :
    raw E H f r U + (tally H V - tally H U)^2 ≤ raw E H f r V := by
  have hh := Terminal.mono H h
  have he : (2*r+1)*tally H U + tally H V * (tally H V + 1) +
      (tally H V - tally H U)^2 ≤
      (2*r+1)*tally H V + tally H U * (tally H U + 1) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hh
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hv
    rw [hb,ha,Nat.add_sub_cancel_left]
    nlinarith
  have := Terminal.mono E h
  have := difference H f h ht
  have := raw_eq E f (hh.trans hv)
  have := raw_eq E f hv
  omega

theorem restore (hd : Disjoint E H) (h : U ⊆ V) (hv : tally H V ≤ r) :
    ∃ W, U ⊆ W ∧ tally H W = tally H U ∧
      raw E H f r W + (tally H V - tally H U)^2 ≤ raw E H f r V := by
  let W := U ∪ (E ∩ V)
  have hw : W ⊆ V := Set.union_subset h Set.inter_subset_right
  have he : tally H W = tally H U := by
    unfold Terminal.count W
    rw [Set.inter_union_distrib_left,← Set.inter_assoc,
      Set.disjoint_iff_inter_eq_empty.mp hd.symm,Set.empty_inter,Set.union_empty]
  refine ⟨W,Set.subset_union_left,he,?_⟩
  rw [← he]
  exact marginal f hw Set.subset_union_right hv

end Square

end QGCT.Gap.Tuple