module

public import QGCT.Masking.QueryVectorIntertwiners

/-!
# A telescoping lower bound when commuting factors are free
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

open Matrix

variable {K W : Type*} [Field K] [Fintype W] [DecidableEq W]

def charge (L : List (Matrix W W K × Matrix W W K)) :=
  (L.map (fun z => (z.1-z.2).rank)).sum

theorem telescope_rank (L : List (Matrix W W K × Matrix W W K)) :
    ((L.map Prod.fst).prod - (L.map Prod.snd).prod).rank ≤ charge L := by
  induction L with
  | nil => simp [charge]
  | cons z L ih =>
    let P := (L.map Prod.fst).prod
    let C := (L.map Prod.snd).prod
    have he : z.1*P-z.2*C=(z.1-z.2)*P-z.2*(C-P) := by
      rw [sub_mul,mul_sub]
      abel
    have hn : (C-P).rank = (P-C).rank := by
      rw [← neg_sub,← neg_one_smul K,Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (by simp))]
    change (z.1*P-z.2*C).rank ≤ (z.1-z.2).rank + charge L
    rw [he]
    exact (operator_sub_rank _ _).trans (Nat.add_le_add (rank_mul_le_left _ _)
      ((rank_mul_le_right _ _).trans (hn.le.trans ih)))

theorem commuting_product (A : Matrix W W K) (L : List (Matrix W W K × Matrix W W K))
    (hc : ∀ z∈L, A*z.2 = z.2*A) :
    A*(L.map Prod.snd).prod=(L.map Prod.snd).prod*A := by
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [List.map_cons,List.prod_cons,← mul_assoc,hc z (List.mem_cons_self ..),mul_assoc,
      ih (fun w hw => hc w (List.mem_cons_of_mem _ hw)),mul_assoc]

theorem movement_charge (A B : Matrix W W K) (U : GL W K)
    (L : List (Matrix W W K × Matrix W W K))
    (hu : (L.map Prod.fst).prod = U.val) (hc : ∀ z∈L, A*z.2 = z.2*A) :
    (A-B).rank ≤ 2*charge L+(U.val*A*(U⁻¹).val-B).rank := by
  have hr := telescope_rank L
  rw [hu] at hr
  exact (movement_error A B _ U (commuting_product A L hc)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hr) _)

section Arithmetic


open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable {r : ℕ} {φ : BitString j → BitString n} {E : Encoder n j}
    {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}
    {Z : Fin (m+1) → BitString n → BitString j} {Y : BitString n → BitString w}


local notation "V" => (Q → BitString n)

theorem Ladder.transport_cost (hT : Ladder E.embed k r T) (hn : 0<n) (hk : 0<k)
    (he : a≠b) (U : GL V ℂ)
    (hU : ∀ i, U.val * operators h s (E.write (T a)) i * (U⁻¹).val =
      operators h s (E.write (T b)) i)
    (u : Fin j → ℂ) (hu : u ≠ 0) (L : List (Matrix V V ℂ × Matrix V V ℂ))
    (hl : (L.map Prod.fst).prod = U.val)
    (hc : ∀ z∈L, combination (operators h s (E.write (T a))) u * z.2 =
      z.2 * combination (operators h s (E.write (T a))) u) :
    (2^n)^(H.index-1)*(r+1) ≤ 2*charge L := by
  have ht := hT.intertwiner h s hn hk he U hU u hu _ (commuting_product _ L hc)
  have hr := telescope_rank L
  rw [hl] at hr
  exact ht.trans (Nat.mul_le_mul_left _ hr)

end Arithmetic

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
