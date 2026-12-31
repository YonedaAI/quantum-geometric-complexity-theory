module

public import QGCT.Gap.TupleCrossingPrep

/-!
# Constructing and accessing the shared bank inputs
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


namespace Crossing

open Edges (Pair Scheme arity tag part)

variable {g G H : ℕ}

variable {u v : BitString (arity g d)} {i j : Fin G} {s b c : Bool}

variable {P : Plan g G}


def prep (g G d : ℕ) := 3*2^g + 12*2^d + (2*G*(2^g+1)+(2^g+1)+(2*2^d+1))

theorem decisions (p : Prop) (a b : Decidable p) : @decide p a = @decide p b := by
  rw [Subsingleton.elim a b]

theorem flag_cost (P : Plan g G) {U : Pool (arity g d)} (hu : Edges.tags g d ⊆ U) :
    Synthesis interpretation U {sharedFlag P} (2^g+1) := by
  have h := predicate (fun w => (P w).1 = none) hu
  apply h.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
  apply Set.mem_singleton_iff.mpr
  funext x
  unfold sharedFlag mode
  exact decisions _ _ _

theorem supply (P : Plan g G) (s : Bool) (d : ℕ) :
    Synthesis interpretation (inputs _) (needed P s d) (prep g G d) := by
  have ht := (Edges.tags_cost g d).union (Edges.pieces_cost g d)
  let U := inputs (arity g d) ∪ (Edges.tags g d ∪ Edges.pieces g d)
  have hi : Edges.tags g d ⊆ U := Set.subset_union_left.trans Set.subset_union_right
  have hp : Edges.pieces g d ⊆ U := Set.subset_union_right.trans Set.subset_union_right
  have hh := ht.comp (((names_cost P s hi).union (flag_cost P hi)).union (equal_cost hp))
  exact hh.mono Set.Subset.rfl
    (Set.union_subset_union Set.subset_union_right Set.Subset.rfl) le_rfl

variable {U : Pool (arity g d)}

theorem named_in (hU : needed P s d ⊆ U) (b : Bool) (i : Fin G) : named P s b i ∈ U :=
  hU (Or.inr (Or.inl (Or.inl ⟨(b,i),rfl⟩)))

theorem flag_in (hU : needed P s d ⊆ U) : sharedFlag P ∈ U :=
  hU (Or.inr (Or.inl (Or.inr rfl)))

theorem equal_in (hU : needed P s d ⊆ U) : equal g d ∈ U :=
  hU (Or.inr (Or.inr rfl))

theorem band_cost (hU : needed P s d ⊆ U) (i : Fin G) (w : BitString d) :
    Synthesis interpretation U {band P s i w} 3 := by
  have hv (b) := digit_in (Set.subset_union_left.trans hU) b false w
  let z := fun b x => named P s b i x && Edges.digit g b false w x
  have he : band P s i w = fun x => z false x || z true x := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [band,z,named,Edges.digit,row,Bool.exists_bool]
  rw [he]
  exact ((Synthesis.of_mem (named_in hU false i)).and (Synthesis.of_mem (hv false))).or
    ((Synthesis.of_mem (named_in hU true i)).and (Synthesis.of_mem (hv true)))

end Crossing

end Cells

end QGCT.Gap.Tuple