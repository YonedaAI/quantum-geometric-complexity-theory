module

public import QGCT.Gap.TupleEdgesGroup

/-!
# Assembling the complete decoder

Two Boolean operations select each coordinate for its
ordered endpoint. One OR combines the two possibilities.
One AND suffices for a vertex, and one for each label.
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


namespace Edges

variable {g G : ℕ}

variable {P : Scheme g G} {u v : BitString (arity g d)} {i j : Fin G}


theorem axes_cost (P : Scheme g G) {U : Pool (arity g d)}
    (hp : pieces g d ⊆ U) (hm : ∀ b, modes P d b ⊆ U) :
    Synthesis interpretation U (axes P d) (6*G*2^d) := by
  let f := fun e : Fin G × Bool × BitString d => axis P e.1 e.2.1 e.2.2
  have hh (e) : Synthesis interpretation U {f e} 3 := by
    have h₁ (b) : hasGroup P d b e.1 ∈ U := hm b ⟨_,rfl⟩
    have h₂ (b) : digit g b e.2.1 e.2.2 ∈ U :=
      hp (Set.mem_iUnion.mpr ⟨(b,e.2.1),e.2.2,rfl⟩)
    exact ((Synthesis.of_mem (h₁ false)).and (Synthesis.of_mem (h₂ false))).or
      ((Synthesis.of_mem (h₁ true)).and (Synthesis.of_mem (h₂ true)))
  have hi := Synthesis.family f (fun _ => 3) hh
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,rows,smul_eq_mul,show G*(2*2^d)*3 = 6*G*2^d by ring] at hi
  exact hi

def fee (g G d : ℕ) := G*(2^d*2^d) + 6*G*2^d + 12*2^d + 5*2^g + 2*G

theorem build (P : Scheme g G) (d : ℕ) :
    Synthesis interpretation (inputs _) (library (arity g d)) (2^(arity g d) + fee g G d) := by
  let H := tags g d ∪ pieces g d
  let U := inputs (arity g d) ∪ H
  let B := modes P d false ∪ modes P d true
  have hi : tags g d ⊆ U := Set.subset_union_left.trans Set.subset_union_right
  have hm : Synthesis interpretation U B ((2^g+G)+(2^g+G)) :=
    (modes_cost P false hi).union (modes_cost P true hi)
  have ha := axes_cost P (U:=U ∪ B)
    ((show pieces g d ⊆ H from Set.subset_union_right).trans
      (Set.subset_union_right.trans Set.subset_union_left))
    (fun b => by cases b; exact Set.subset_union_left.trans Set.subset_union_right
                 exact Set.subset_union_right.trans Set.subset_union_right)
  have hh := ((tags_cost g d).union (pieces_cost g d)).trans
    (hm.trans (ha.trans ((vertices P Set.subset_union_right).trans
      (terminals P Set.subset_union_right))))
  apply hh.mono Set.Subset.rfl Set.Subset.rfl
  unfold fee
  exact le_of_eq (by ring)

theorem cost (g d : ℕ) :
    poolCost (library (arity g d)) ≤ 2^(arity g d) + fee g (groups g) d := by
  obtain ⟨P⟩ := exists_scheme g
  exact cost_from_inputs (build P d)

end Edges

end Cells

end QGCT.Gap.Tuple