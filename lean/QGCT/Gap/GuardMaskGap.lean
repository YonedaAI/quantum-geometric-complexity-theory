module

public import QGCT.Gap.GuardMaskSupport

/-!
# Exponentially many challenges at every masking width

A challenge hides one rejecting address. Its ordinary
cost, optimal price and finite batch cost all exceed
those of a common reference. The ordinary increase is
larger than the price increase by at least m/2 minus
four, with one further gate allowed when d is zero.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Scatter

open BooleanSemantics Slices
open Slices.Lift (front rear)

variable {h : Wire n} {u : Wire (n+r)} {d N : ℕ}



def trial (a : BitString n) (m d : ℕ) := Xor.hard (miss a) m (d+1)
def reference (n m d : ℕ) := Xor.easy n m (d+1)
def extra (d : ℕ) : ℕ := if d = 0 then 1 else 0

theorem miss_live (hn : 0 < n) (a : BitString n) : ¬Static (miss a) := by
  rintro ⟨b,hb⟩
  have he := miss_support a
  rw [hb] at he
  have h : Support.support (n:=n) (fun _ => b) = ∅ := by
    ext i
    simp [Support.Uses]
  rw [h,card_empty] at he
  omega

theorem rejected (a : BitString n) : Xor.rejected (miss a) = 1 := by
  simp [Xor.rejected,miss,Finset.filter_eq']

theorem one_row (a : BitString n) : ∃ s, miss a s = false := ⟨a,by simp [miss]⟩

theorem distance (a : BitString n) (m d : ℕ) :
    Xor.distance (trial a m d) (reference n m d) = 2^(d+1) * 26^m := by
  rw [trial,reference,Xor.hard_distance,rejected,mul_one]

theorem easy_upper (n m d : ℕ) : poolCost {reference n m d} ≤ 4*d + extra d := by
  cases d with
  | zero => exact Xor.easy_cost _ _ _
  | succ d =>
    induction d with
    | zero =>
      have he : reference n m 1 = balancedLift
          (Bool.not ∘ source (0 : Fin (n+7*m+1))) := by
        funext x
        simp [reference,Xor.easy,maskParity,balancedLift,source]
      rw [he,Xor.sharp_lower,Xor.neg_source_cost]
      decide
    | succ d ih =>
      have h : ¬ Static (reference n m (d+1)) := Xor.live _
      have hh : poolCost {reference n m (d+1+1)} ≤ poolCost {reference n m (d+1)} + 4 :=
        (Xor.ordinary h 1).2
      have h₀ : extra (d+1) = 0 := by simp [extra]
      omega

theorem ordinary (hn : 0 < n) (a : BitString n) (m d : ℕ) :
    4*d + n + 11*m ≤ poolCost {trial a m d} ∧
    poolCost {trial a m d} ≤ 4*d + n + 11*m + 4 := by
  have hl := masked (one_row a) m d
  rw [miss_support] at hl
  have hu := (Xor.hard_cost (miss_live hn a) m (d+1)).2.1
  have hv := miss_cost hn a
  exact ⟨hl,by unfold trial; omega⟩

theorem relative_batch (hn : 0 < n) (a : BitString n) (m d N : ℕ) :
    batchCost {reference n m d} N + N*(n+7*m) ≤ batchCost {trial a m d} N ∧
    batchCost {trial a m d} N + m*(N/2) ≤
      batchCost {reference n m d} N + N*(n+11*m+4) := by
  have hl := batch_lower (miss_live hn a) m d N
  rw [miss_support] at hl
  refine ⟨hl,(hard_batch (miss a) m (d+1) N).trans ?_⟩
  rw [Nat.add_assoc n (11*m) 4,Nat.mul_add N n,← Nat.add_assoc _ (N*n)]
  exact Nat.add_le_add_right (Nat.add_le_add_left ((batchCost_upper _ _).trans
    (Nat.mul_le_mul_left _ (miss_cost hn a))) _) _

theorem relative_price (hn : 0 < n) (a : BitString n) (m d : ℕ) :
    maximumPrice {reference n m d} + n + 7*m ≤ maximumPrice {trial a m d} ∧
    maximumPrice {trial a m d} ≤ maximumPrice {reference n m d} + n + 21*m/2 + 4 := by
  have hl := price_lower (miss_live hn a) m d
  rw [miss_support] at hl
  have hh := hard_price (miss a) m (d+1)
  have hu : maximumPrice {miss a} ≤ n :=
    (Voting.maximum_cost _).trans (by exact_mod_cast miss_cost hn a)
  push_cast at hl hh
  unfold reference trial
  constructor
  · linarith only [hl]
  linarith only [hh,hu]

theorem relative_savings (hn : 0 < n) (a : BitString n) (m d N : ℕ) :
    batchCost {trial a m d} N + N*poolCost {reference n m d} + m*(N/2) ≤
      N*poolCost {trial a m d} + batchCost {reference n m d} N + N*(4+extra d) := by
  have he := Nat.mul_le_mul_left N (easy_upper n m d)
  have hl := Nat.mul_le_mul_left N (ordinary hn a m d).1
  have hh := (relative_batch hn a m d N).2
  rw [Nat.mul_add] at he
  rw [Nat.mul_add,Nat.mul_add] at hl hh
  rw [Nat.mul_add]
  omega

theorem relative_gap (hn : 0 < n) (a : BitString n) (m d : ℕ) :
    Xor.saving (reference n m d) + m/2 ≤ Xor.saving (trial a m d) + 4 + extra d := by
  have he : (poolCost {reference n m d}:ℝ) ≤ 4*d + extra d := by exact_mod_cast easy_upper n m d
  have hl : 4*(d:ℝ) + n + 11*m ≤ poolCost {trial a m d} := by exact_mod_cast (ordinary hn a m d).1
  unfold Xor.saving
  linarith only [he,hl,(relative_price hn a m d).2]

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
