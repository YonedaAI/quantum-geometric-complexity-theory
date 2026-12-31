module

public import QGCT.Gap.TwistValues

/-!
# Constructing the optimal color weights

Translate the local halving weights back to global colors.
The red weight at each connecting input edge is exactly the
prescribed integer in global coordinates.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r k b : ℕ}

variable {o : Mode k} {u : Edge k → Color → ℕ}

variable {z : Path k}

def dye (o : Mode k) (b : ℕ) (z : Path k) (e : Edge k) (c : Color) : ℕ :=
  let (i,j) := e
  let x := localValue o b z i
  let p := previousValue o b z i
  if j = 0 then tone (b-2*x) x x c
  else if j = 1 then tone x (b-x) 0 c
  else if j = 2 then tone x 0 (b-x) c
  else if j = 3 then tone (b-x) x 0 c
  else if j = 4 then tone 0 (b-x) x c
  else if j = 5 then tone (2*x) (b-2*x) 0 c
  else if j = 6 then tone 0 x (b-x) c
  else tone (b-p) 0 p c

namespace Solution

variable (h : Solution o b z)
include h

theorem support : (graph k).Supported (dye o b z) := by
  rintro ⟨i,j⟩ c
  have hh := h.initial_red i
  fin_cases j <;> fin_cases c <;> simp [graph,list,dye,tone]
  grind

theorem row (e : Edge k) : Graph.row (dye o b z) e = b := by
  obtain ⟨i,j⟩ := e
  have ht := h.twice i
  have hp := h.prior_le i
  rw [row_sum]
  fin_cases j <;> simp [dye,tone] <;> omega

theorem node_bound (i : Fin k) (j : Fin 6) (c : Color) :
    (graph k).port (warp o (dye o b z)) (node i j) c ≤ b := by
  by_cases hj : j = 5
  · subst j
    rw [at_f]
    exact component (fun e => (row_warp o (dye o b z) e).le.trans (h.row e).le) _ _
  rw [warp_node _ _ _ _ _ hj]
  generalize swap (o i) c = r
  have ht := h.twice i
  fin_cases j <;> fin_cases r <;>
    simp [at_a,at_b,at_c,at_d,at_e,dye,tone] at hj ⊢ <;> omega

theorem global_input (i : Fin k) (c : Color) :
    warp o (dye o b z) (i,5) c = tone (z i.castSucc) (b-z i.castSucc) 0 c := by
  have := h.bound i.castSucc
  fin_cases c <;> simp [warp,dye,sign,tone,h.double] <;>
    cases hi : o i <;> simp [reflect]
  omega

theorem first_link (i : Fin k) (hi : i.val = 0) (c : Color) :
    (graph k).port (warp o (dye o b z)) (link i.castSucc) c ≤ b := by
  rw [Dyadic.first _ _ _ hi,h.global_input]
  have he : i.castSucc = 0 := Fin.ext hi
  fin_cases c <;> simp [warp,dye,sign,previousValue,he,h.initial,reflect,tone]

theorem middle_link (i j : Fin k) (he : i.castSucc = j.succ) (c : Color) :
    (graph k).port (warp o (dye o b z)) (link i.castSucc) c ≤ b := by
  rw [internal _ _ _ _ he,h.global_input]
  have := h.bound j.succ
  fin_cases c <;> cases hj : o j <;>
    simp [warp,dye,sign,he,hj,previousValue,localValue,reflect,tone] <;> omega

theorem link_bound (r : Fin (k+1)) (c : Color) :
    (graph k).port (warp o (dye o b z)) (link r) c ≤ b := by
  rcases link_cases r with ⟨i,rfl⟩ | ⟨j,rfl,he⟩ | rfl
  · by_cases hi : i.val = 0
    · exact h.first_link i hi c
    obtain ⟨j,he⟩ := previous i hi
    exact h.middle_link i j he c
  · rw [last _ _ _ he]
    exact component (fun e => (row_warp o (dye o b z) e).le.trans (h.row e).le) _ _
  rw [zero]
  exact Nat.zero_le _

theorem coloring : (variant o).Coloring b (warp o (dye o b z)) := by
  refine ⟨(supported _ _).mpr h.support,fun e => (row_warp _ _ _).trans (h.row e),?_⟩
  rintro (⟨i,j⟩|r) c
  · exact h.node_bound i j c
  exact h.link_bound r c

end Solution

end QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist
