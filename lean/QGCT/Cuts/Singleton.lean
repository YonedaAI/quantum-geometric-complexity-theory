module

public import QGCT.Cuts.Mix

/-!
# An input-independent price bound for any one newly isolated point
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

variable {C : ℝ}

theorem singleton {r : Row n} (hC : Gain C) (hr : r.points ⊆ R) (hx : x ∈ R \ H) :
    ((R \ H).card:ℝ)^2 * (amount r H {x} - amount r H (R \ H)) ≤
      100 * (C * 2^(R.card+(R \ H).card) * energy r H) := by
  let U := R \ H
  have hc := hC.pos
  have hs : 0 ≤ ∑ c : Cell, seen r H (tilt c) := sum_nonneg fun _ _ => seen_pos _ _ _
  refine (probes hx).bound _ _ ?_ ?_ ?_
  · refine (fair_bound r hr hx).trans (mul_le_mul ?_ ?_ (seen_pos _ _ _)
      (mul_nonneg hc.le (by positivity)))
    · exact le_mul_of_one_le_left (by positivity) (le_trans (by norm_num) hC.1)
    exact (le_add_of_nonneg_right (linear_pos r H)).trans (le_add_of_nonneg_right hs)
  · intro B hb D hd hn
    exact (sparse_bound hC r hr hb hd hn).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (seen_pos r H fair)).trans (le_add_of_nonneg_right hs))
      (mul_nonneg hc.le (by positivity)))
  intro B hb D hd hn
  obtain ⟨c,he⟩ := uneven_bound hC r hr hx hb hd hn
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc.le (by positivity)))
  exact (single_le_sum (f := fun c => seen r H (tilt c))
    (fun _ _ => seen_pos _ _ _) (mem_univ c)).trans
    (le_add_of_nonneg_left (add_nonneg (seen_pos _ _ _) (linear_pos _ _)))

def complement (H : Finset (BitString n)) : BooleanFunction n := fun y => !flag H y

def entry (r : Row n) (H : Finset (BitString n)) :=
  r.charge (ground H) (complement H)

theorem entry_pos (r : Row n) (H : Finset (BitString n)) : 0 ≤ entry r H :=
  r.nonneg _ _

theorem entry_budget {I : Type*} [Fintype I] (p : Model n I) (H : Finset (BitString n)) :
    ∑ i, entry (p.row i) H ≤ 1 :=
  p.step _ .not (fun _ => flag H) (fun _ => flag_mem (Subset.refl H))

theorem entry_eq (r : Row n) (hr : r.points ⊆ R) (H : Finset (BitString n)) :
    amount r H (R \ H) - r.value (ground H) = entry r H := by
  exact congrArg (· - r.value (ground H)) (r.agree _ (fun y hy => by
    simp [flag,complement,hr hy]))

end QGCT.Cuts
