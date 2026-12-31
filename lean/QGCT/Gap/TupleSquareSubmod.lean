module

public import QGCT.Gap.TupleSquareValue

/-!
# The capped minimum is submodular

Below threshold, use the union and intersection of the
witnesses. Above threshold, restore all terminal labels of
one witness on the intersection. The raw saving there pays
for the entire gap from the other witness to the cap.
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


theorem saturated (hd : Disjoint E H) (hu : tally H U ≤ r) (hv : tally H V ≤ r)
    (hh : r ≤ tally H (U ∪ V)) :
    r^2 + value E H f r (U ∩ V) ≤ raw E H f r U + raw E H f r V := by
  obtain ⟨W,hw,he,hi⟩ := restore (f:=f) hd (Set.inter_subset_left (t:=V)) hu
  have hw' : tally H W ≤ r := he.trans_le
    ((Terminal.mono H Set.inter_subset_left).trans hu)
  have := upper E f hw hw'
  have := raw_lower E f hv
  have := Terminal.square H U V
  have := Nat.pow_le_pow_left
    (show r - tally H V ≤ tally H U - tally H (U ∩ V) by omega) 2
  omega

theorem joined (hd : Disjoint E H) (hu : tally H U ≤ r) (hv : tally H V ≤ r) :
    value E H f r (U ∪ V) + value E H f r (U ∩ V) ≤ raw E H f r U + raw E H f r V := by
  rcases le_total r (tally H (U ∪ V)) with hh|hh
  · exact (Nat.add_le_add_right (cap _ _ _ _ _) _).trans (saturated hd hu hv hh)
  have hi := (Terminal.mono H (Set.inter_subset_left (t:=V))).trans hu
  exact (Nat.add_le_add (upper E f Set.Subset.rfl hh) (upper E f Set.Subset.rfl hi)).trans
    (raw_square _ _ hh)

theorem submod (hd : Disjoint E H) (f : Code n → BooleanFunction n) (r : ℕ) (S T : Pool n) :
    value E H f r (S ∪ T) + value E H f r (S ∩ T) ≤ value E H f r S + value E H f r T := by
  have hm := increasing E H f r
  by_cases hs : value E H f r S < r^2
  · by_cases ht : value E H f r T < r^2
    · obtain ⟨U,hu,hh,he⟩ := attain hs
      obtain ⟨V,hv,hj,hg⟩ := attain ht
      rw [← he,← hg]
      exact (Nat.add_le_add (hm (Set.union_subset_union hu hv))
        (hm (Set.inter_subset_inter hu hv))).trans (joined hd hh.le hj.le)
    rw [add_comm (value E H f r S)]
    exact Nat.add_le_add ((cap _ _ _ _ _).trans (not_lt.mp ht)) (hm Set.inter_subset_left)
  exact Nat.add_le_add ((cap _ _ _ _ _).trans (not_lt.mp hs)) (hm Set.inter_subset_right)

end Square

end QGCT.Gap.Tuple