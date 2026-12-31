module

public import QGCT.Gap.TwistGraph

/-!
# Isolating a stage without changing its internal rows

Remove all other edges and the final leaf edge. The two
connectors now carry at most one edge each, so the original
untwisted inequalities apply without any change.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r k b : ℕ}

variable {o : Mode k} {u : Edge k → Color → ℕ}

def isolate (u : Edge k → Color → ℕ) (i : Fin k) (e : Edge k) (c : Color) :=
  if e.1 = i ∧ e.2 ≠ 7 then u e c else 0

theorem warp_node (o : Mode k) (u : Edge k → Color → ℕ)
    (i : Fin k) (j : Fin 6) (c : Color) (hj : j ≠ 5) :
    (graph k).port (warp o u) (node i j) c = (graph k).port u (node i j) (swap (o i) c) := by
  fin_cases j <;> simp [at_a,at_b,at_c,at_d,at_e,warp,sign] at hj ⊢

theorem link_single (u : Edge k → Color → ℕ) (i : Fin k) (r : Fin (k+1)) (c : Color) :
    (graph k).port (isolate u i) (link r) c =
      (if r = i.castSucc then u (i,5) c else 0) + (if r = i.succ then u (i,6) c else 0) := by
  rw [at_link,sum_eq_single i,sum_eq_single i,sum_eq_single i]
  · simp [isolate]
  all_goals first | (intro j _ hn; simp [isolate,hn]) | simp

theorem component {w : Edge k → Color → ℕ} (h : ∀ e, Graph.row w e ≤ b)
    (e : Edge k) (c : Color) : w e c ≤ b :=
  (single_le_sum (f:=w e) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans (h e)

namespace Fits

variable (h : Fits o b u)
include h

theorem edge (i : Fin k) (j : Fin 8) :
    u (i,j) 0 + u (i,j) 1 + u (i,j) 2 + loss b u i j = b := by
  rw [← row_sum,loss,Nat.add_sub_of_le (h.bound _)]

theorem loose (i : Fin k) : Loose b (isolate u i) := by
  constructor
  · intro e c hc
    simp [isolate,h.support _ _ hc]
  · intro e
    refine le_trans ?_ (h.bound e)
    exact sum_le_sum fun c _ => by unfold isolate; split <;> omega
  rintro (⟨r,j⟩|r) c
  · by_cases he : r = i
    · subst r
      by_cases hj : j = 5
      · subst j
        simp [at_f,isolate]
      have ht := h.capacity (node i j) (swap (o i) c)
      rw [warp_node _ _ _ _ _ hj,swap_swap] at ht
      fin_cases j <;> simp [at_a,at_b,at_c,at_d,at_e,isolate] at hj ht ⊢ <;> exact ht
    fin_cases j <;> simp [at_a,at_b,at_c,at_d,at_e,at_f,isolate,he]
  rw [link_single]
  have hn : i.castSucc ≠ i.succ := by intro h'; have := congrArg Fin.val h'; simp at this
  have := component h.bound (i,5) c
  have := component h.bound (i,6) c
  split_ifs <;> grind

theorem local_error (i : Fin k) :
    u (i,5) 0 ≤ 2*u (i,6) 1 + 2*loss b u i 0 + 2*loss b u i 1 +
      loss b u i 2 + loss b u i 3 + loss b u i 4 + 2*loss b u i 6 ∧
    2*u (i,6) 1 ≤ u (i,5) 0 + 2*loss b u i 0 + loss b u i 1 +
      2*loss b u i 2 + loss b u i 3 + 2*loss b u i 5 := by
  simpa [loss,Graph.row,isolate] using (h.loose i).second_red i

end Fits

end QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist
