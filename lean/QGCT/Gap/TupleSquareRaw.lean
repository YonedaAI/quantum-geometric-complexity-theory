module

public import QGCT.Gap.TupleSquareHits

/-!
# Submodular control below a fixed helper threshold

Each pair of ordered witnesses for a terminal pays two
units. Reserve 2r+1 per helper up to r helpers. Within this
range the net score remains nonnegative and submodular.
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


def raw (E H : Pool n) (f : Code n → BooleanFunction n) (r : ℕ) (U : Pool n) :=
  (2*r+1)*tally H U + 2*tally E U - hits E H f U

theorem raw_eq (E : Pool n) (f : Code n → BooleanFunction n) (hh : tally H U ≤ r) :
    raw E H f r U + hits E H f U = (2*r+1)*tally H U + 2*tally E U := by
  apply Nat.sub_add_cancel
  apply (hits_le E H f U).trans
  rw [Nat.mul_comm (tally H U)]
  exact (Nat.mul_le_mul_right _ (by omega : tally H U + 1 ≤ 2*r+1)).trans (Nat.le_add_right _ _)

theorem raw_lower (E : Pool n) (f : Code n → BooleanFunction n) (hh : tally H U ≤ r) :
    r^2 + 2*tally E U ≤ raw E H f r U + (r-tally H U)^2 := by
  have he : r^2 + tally H U * (tally H U + 1) =
      (2*r+1)*tally H U + (r-tally H U)^2 := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hh
    rw [hm,Nat.add_sub_cancel_left]
    ring
  have := raw_eq E f hh
  have := hits_le E H f U
  omega

theorem raw_final (E : Pool n) (f : Code n → BooleanFunction n) (hh : tally H U ≤ r) :
    2*tally E U ≤ raw E H f r U := by
  have := raw_lower E f hh
  have := Nat.pow_le_pow_left (Nat.sub_le r (tally H U)) 2
  omega

theorem raw_square (E : Pool n) (f : Code n → BooleanFunction n)
    (hh : tally H (U ∪ V) ≤ r) :
    raw E H f r (U ∪ V) + raw E H f r (U ∩ V) ≤ raw E H f r U + raw E H f r V := by
  have hu := (Terminal.mono H (Set.subset_union_left (s:=U))).trans hh
  have hv := (Terminal.mono H (Set.subset_union_right (t:=V))).trans hh
  have hi := (Terminal.mono H (Set.inter_subset_left (t:=V))).trans hu
  have he := congrArg ((2*r+1)*·) (Terminal.square H U V)
  rw [mul_add,mul_add] at he
  have := Terminal.square E U V
  have := hits_square E H f U V
  have := raw_eq E f hu
  have := raw_eq E f hv
  have := raw_eq E f hi
  have := raw_eq E f hh
  omega

end Square

end QGCT.Gap.Tuple