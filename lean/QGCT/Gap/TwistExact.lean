module

public import QGCT.Gap.TwistColoring
public import QGCT.Gap.DenRound
public import QGCT.Gap.DenPayments

/-!
# Every orientation starting with red has the same exact denominator

The row deficits vanish in a tight coloring. The binary
endpoint identity then forces divisibility by the full
power of two because the first orientation is fixed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r k b : ℕ}

variable {o : Mode k} {u : Edge k → Color → ℕ}

theorem count (o : Mode k) : (variant o).family.card = 17*k - 1 := by
  rw [← request_size k,Graph.family_eq,Graph.family_eq,card_image_of_injective _
    (variant o).request_injective,card_image_of_injective _ (graph k).request_injective,
    card_filter,card_filter]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let e : Edge k := (i,j)
  exact Equiv.sum_comp (swap (sign o e) : Color ≃ Color)
    (fun c => if list e c then (1:ℕ) else 0)

theorem size (o : Mode k) : (variant o).size = 17*k - 1 + 8*k := by
  rw [Graph.size,count]
  simp [Edge,Nat.mul_comm]

theorem coprime (o : Mode k) (ho : ∀ i, i.val = 0 → o i = false) :
    Nat.Coprime (2^k) (1+total o) := by
  cases k with
  | zero => simp
  | succ k =>
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left,total_succ,ho 0 rfl]
    exact ⟨total (fun i : Fin k => o i.succ),by simp [digit,Nat.add_comm]⟩

theorem Fits.divisible (h : Fits o b u) (ho : ∀ i, i.val = 0 → o i = false)
    (he : totalLoss b u = 0) : 2^k ∣ b := by
  let z := state o b u
  have hz : ∑ i, excess o b z i = 0 := by
    rw [mismatch_count]
    exact Nat.eq_zero_of_le_zero ((h.accumulated ho).trans_eq (by rw [he,Nat.mul_zero]))
  have hw (i : Places k) : excess o b z i = 0 := Nat.eq_zero_of_le_zero
    ((single_le_sum (f:=excess o b z) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hz)
  have ht := balance o b z (state_zero o b u)
  simp only [sumBits,hw,mul_zero,sum_const_zero,add_zero] at ht
  apply (coprime o ho).dvd_of_dvd_mul_right
  exact ⟨z (Fin.last _),by rw [ht,mul_add,mul_one]⟩

variable (ho : ∀ i : Fin k, i.val = 0 → o i = false)
include ho

theorem feasible (b : ℕ) : (∃ u, (variant o).Coloring b u) ↔ 2^k ∣ b := by
  constructor
  · rintro ⟨w,hw⟩
    have ht (e) : Graph.row (warp o w) e = b := (row_warp _ _ _).trans (hw.exact e)
    have h : Fits o b (warp o w) :=
      ⟨(supported _ _).mp (by rw [warp_warp]; exact hw.supported),fun e => (ht e).le,
        by rw [warp_warp]; exact hw.capacity⟩
    exact h.divisible ho (by simp [totalLoss,loss,ht])
  rintro ⟨m,rfl⟩
  rw [Nat.mul_comm]
  exact ⟨_,(solvable o ho m).coloring⟩

theorem maximum : maximumPrice (outputs (variant o).family) = (variant o).size :=
  (variant o).maximum (by positivity) ((feasible ho (2^k)).mpr (dvd_refl _))

theorem ordinary : poolCost (outputs (variant o).family) = (variant o).size :=
  (variant o).ordinary (maximum ho)

theorem budget (hb : 0 < b) :
    Block.Attains (variant o).family b ↔ 2^k ∣ b :=
  ((variant o).budget (maximum ho) hb).trans (feasible ho b)

end QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist
