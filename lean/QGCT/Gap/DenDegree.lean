module

public import QGCT.Gap.DenPalette

/-!
# The incident edges in each internal vertex constraint

Eight edges per stage suffice. The six vertex types within
a stage have degrees three, three, two, three, one and one.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}



variable {u : Edge k → Color → ℕ}

theorem sum8 (w : Fin 8 → ℕ) :
    ∑ i, w i = w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 := by
  simp [Fin.sum_univ_succ,Nat.add_assoc]

theorem row_sum (u : Edge k → Color → ℕ) (i : Fin k) (j : Fin 8) :
    Graph.row u (i,j) = u (i,j) 0 + u (i,j) 1 + u (i,j) 2 := by
  simp [Graph.row,Color,Fin.sum_univ_succ,Nat.add_assoc]

variable (u : Edge k → Color → ℕ) (i : Fin k) (c : Color)

theorem local_port (j : Fin 6) :
    (graph k).port u (node i j) c =
      ∑ l : Fin 8, if (graph k).adjacent (node i j) (i,l) then u (i,l) c else 0 := by
  rw [Graph.port,Fintype.sum_prod_type]
  apply sum_eq_single i
  · intro a _ hn
    apply sum_eq_zero
    intro l _
    apply ite_eq_right
    fin_cases l <;> simp [Graph.adjacent,graph,node,link,left,right,Ne.symm hn]
  simp

theorem at_a :
    (graph k).port u (node i 0) c = u (i,0) c + u (i,1) c + u (i,2) c := by
  rw [local_port,sum8]
  simp [Graph.adjacent,graph,node,link,left,right]

theorem at_b :
    (graph k).port u (node i 1) c = u (i,0) c + u (i,5) c + u (i,6) c := by
  rw [local_port,sum8]
  simp [Graph.adjacent,graph,node,link,left,right]

theorem at_c :
    (graph k).port u (node i 2) c = u (i,1) c + u (i,3) c := by
  rw [local_port,sum8]
  simp [Graph.adjacent,graph,node,link,left,right]

theorem at_d :
    (graph k).port u (node i 3) c = u (i,2) c + u (i,3) c + u (i,4) c := by
  rw [local_port,sum8]
  simp [Graph.adjacent,graph,node,link,left,right]

theorem at_e : (graph k).port u (node i 4) c = u (i,4) c := by
  rw [local_port,sum8]
  simp [Graph.adjacent,graph,node,link,left,right]

theorem at_f : (graph k).port u (node i 5) c = u (i,7) c := by
  rw [local_port,sum8]
  simp [Graph.adjacent,graph,node,link,left,right]

end QGCT.Gap.Cover.Separate.Lists.Dyadic
