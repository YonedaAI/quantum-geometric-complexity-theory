module

public import QGCT.Gap.TupleCrossingTail

/-!
# Building the remaining labels in the intersection pool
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

variable {U : Pool (arity g d)}


def corners (R : Scheme g (H+G)) (d : ℕ) : Pool (arity g d) :=
  Set.range fun e : Edges.Vertices H d =>
    Edges.vertex R (e.1.castAdd G) e.2.1 e.2.2

theorem corners_cost (R : Scheme g (H+G)) (hu : Edges.axes R d ⊆ U) :
    Synthesis interpretation U (corners R d) (H*(2^d*2^d)) := by
  let f := fun e : Edges.Vertices H d => Edges.vertex R (e.1.castAdd G) e.2.1 e.2.2
  have hv (e) : Synthesis interpretation U {f e} 1 := by
    have hm (c) (w : BitString d) : Edges.axis R (e.1.castAdd G) c w ∈ U :=
      hu ⟨(e.1.castAdd G,c,w),rfl⟩
    exact (Synthesis.of_mem (hm false e.2.1)).and (Synthesis.of_mem (hm true e.2.2))
  simpa [f,corners,Edges.Vertices,rows] using Synthesis.family f (fun _ => 1) hv

theorem finish (P : Plan g G) (Q : Tail G H) (hu : corners (scheme P Q) d ⊆ U) :
    Synthesis interpretation U (labels (initial P d)ᶜ) (initial P d)ᶜ.ncard := by
  apply labels_cost
  intro v hv
  have he (b) : Edges.endpoint (scheme P Q) v b ∈ U := by
    obtain ⟨i,hi⟩ := small_group (v:=v) P Q hv b
    rw [Edges.endpoint,hi]
    exact hu ⟨(i,part v b false,part v b true),rfl⟩
  unfold atom
  rw [Edges.reflect (scheme P Q)]
  exact (Synthesis.of_mem (he false)).and (Synthesis.of_mem (he true))

def tailFee (g G H d : ℕ) :=
  H*(2^d*2^d) + 6*(H+G)*2^d + 12*2^d + 5*2^g + 2*(H+G)

theorem remaining (P : Plan g G) (Q : Tail G H) (d : ℕ) :
    poolCost (labels (initial P d)ᶜ) ≤ (initial P d)ᶜ.ncard + tailFee g G H d := by
  let R := scheme P Q
  let L := Edges.tags g d ∪ Edges.pieces g d
  let V := inputs (arity g d) ∪ L
  let B := Edges.modes R d false ∪ Edges.modes R d true
  have hi : Edges.tags g d ⊆ V := Set.subset_union_left.trans Set.subset_union_right
  have hm : Synthesis interpretation V B ((2^g+(H+G))+(2^g+(H+G))) :=
    (Edges.modes_cost R false hi).union (Edges.modes_cost R true hi)
  have ha := Edges.axes_cost R (U:=V ∪ B)
    ((show Edges.pieces g d ⊆ L from Set.subset_union_right).trans
      (Set.subset_union_right.trans Set.subset_union_left))
    (fun b => by cases b; exact Set.subset_union_left.trans Set.subset_union_right
                 exact Set.subset_union_right.trans Set.subset_union_right)
  have hh := ((Edges.tags_cost g d).union (Edges.pieces_cost g d)).trans
    (hm.trans (ha.trans ((corners_cost R Set.subset_union_right).trans
      (finish P Q Set.subset_union_right))))
  apply (cost_from_inputs hh).trans
  unfold tailFee
  exact le_of_eq (by ring)

end Crossing

end Cells

end QGCT.Gap.Tuple