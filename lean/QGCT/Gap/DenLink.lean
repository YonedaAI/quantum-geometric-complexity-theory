module

public import QGCT.Gap.DenDegree

/-!
# The connecting vertices of the chain

Each internal connector receives a green share from the
previous stage, the new red input edge and a two-color edge.
At the two ends only one side is present.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}



variable {u : Edge k → Color → ℕ}

variable (u : Edge k → Color → ℕ) (c : Color)

theorem at_link (r : Fin (k+1)) :
    (graph k).port u (link r) c =
      (∑ i : Fin k, if r = i.castSucc then u (i,5) c else 0) +
      (∑ i : Fin k, if r = i.succ then u (i,6) c else 0) +
      (∑ i : Fin k, if r = i.castSucc then u (i,7) c else 0) := by
  rw [Graph.port,Fintype.sum_prod_type,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum8]
  simp [Graph.adjacent,graph,node,link,left,right]

theorem leading (i : Fin k) :
    (graph k).port u (link i.castSucc) c = u (i,5) c +
      (∑ j : Fin k, if i.castSucc = j.succ then u (j,6) c else 0) + u (i,7) c := by
  rw [at_link]
  simp

theorem first (i : Fin k) (hi : i.val = 0) :
    (graph k).port u (link i.castSucc) c = u (i,5) c + u (i,7) c := by
  rw [leading]
  have hh (j : Fin k) : i.castSucc ≠ j.succ := by
    intro h
    have := congrArg Fin.val h
    simp [hi] at this
  simp [hh]

theorem internal (i j : Fin k) (he : i.castSucc = j.succ) :
    (graph k).port u (link i.castSucc) c = u (i,5) c + u (j,6) c + u (i,7) c := by
  rw [leading,he]
  simp

theorem last (j : Fin k) (he : j.succ = Fin.last k) :
    (graph k).port u (link j.succ) c = u (j,6) c := by
  have hh (i : Fin k) : j.succ ≠ i.castSucc := by
    rw [he]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  rw [at_link]
  simp [hh]

theorem zero (u : Edge 0 → Color → ℕ) (r : Fin (0+1)) :
    (graph 0).port u (link r) c = 0 := by
  rw [at_link]
  simp

theorem previous (i : Fin k) (hi : i.val ≠ 0) : ∃ j : Fin k, i.castSucc = j.succ :=
  ⟨⟨i.val-1,by omega⟩,by ext; simp; omega⟩

theorem link_cases (r : Fin (k+1)) :
    (∃ i : Fin k, r = i.castSucc) ∨ (∃ j : Fin k, r = j.succ ∧ j.succ = Fin.last k) ∨ k = 0 := by
  by_cases he : r.val < k
  · exact .inl ⟨⟨r.val,he⟩,rfl⟩
  by_cases hn : k = 0
  · exact .inr (.inr hn)
  exact .inr (.inl ⟨⟨k-1,by omega⟩,by ext; simp; omega,by ext; simp; omega⟩)

end QGCT.Gap.Cover.Separate.Lists.Dyadic
