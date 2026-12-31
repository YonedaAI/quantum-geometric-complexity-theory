module

public import QGCT.Gap.TupleSquareProgram

/-!
# Fully balanced label partitions

Mark every nonterminal wire other than an old data input
as eligible. At most k eligible wires are initially free.
Each pair of distinct labels takes both unequal patterns
and has a shared negative row.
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


variable {V : Table (n+k) k}


def data (n k : ℕ) : Pool (n+k) :=
  Set.range fun i : Fin n => fun z : BitString (n+k) => z (Fin.castAdd k i)

def allowed (V : Table (n+k) k) : Pool (n+k) := (Set.range V ∪ data n k)ᶜ

theorem seed_count (V : Table (n+k) k) :
    Terminal.count (allowed V) (inputs _) ≤ k := by
  let u := fun i : Fin k => fun z : BitString (n+k) => z (Fin.natAdd n i)
  have hi : allowed V ∩ inputs _ ⊆ u '' Set.univ := by
    rintro _ ⟨h,⟨i,rfl⟩⟩
    cases i using Fin.addCases with
    | left i => exact (h (Or.inr ⟨i,rfl⟩)).elim
    | right i => exact ⟨i,Set.mem_univ _,rfl⟩
  exact ((Set.ncard_mono hi).trans Set.ncard_image_le).trans
    (by rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin])

theorem third (hk : 2 ≤ k) (w a : BitString k) :
    ∃ t : BitString k, w ≠ t ∧ a ≠ t := by
  by_contra! h
  have hi : (Set.univ : Set (BitString k)) ⊆ {w,a} := by
    intro t _
    by_cases ht : w = t
    · exact Or.inl ht.symm
    exact Or.inr (h t ht).symm
  have hh := (Set.ncard_mono hi).trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,rows,Set.ncard_singleton] at hh
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  omega

theorem Regular.different (h : Regular V) (hn : w ≠ a) {z : BitString (n+k)}
    (ha : V a z = true) : V w z = false :=
  Bool.eq_false_iff.mpr (fun hm => hn ((h.total _).unique hm ha))

theorem Regular.row (h : Regular V) (hk : 2 ≤ k) (w : BitString k) (x : BitString n) (b : Bool) :
    ∃ y, V w (Fin.append x y) = b := by
  cases b with
  | true => exact (h.balanced x w).exists
  | false =>
    obtain ⟨a,ha,_⟩ := third hk w w
    obtain ⟨y,hy⟩ := (h.balanced x a).exists
    exact ⟨_,h.different ha hy⟩

theorem Regular.opposites (h : Regular V) (hn : w ≠ a) (b : Bool) :
    ∃ z, V w z = b ∧ V a z = !b := by
  cases b with
  | true =>
    obtain ⟨y,hy⟩ := (h.balanced (fun _ => true) w).exists
    exact ⟨_,hy,h.different hn.symm hy⟩
  | false =>
    obtain ⟨y,hy⟩ := (h.balanced (fun _ => true) a).exists
    exact ⟨_,h.different hn hy,hy⟩

end Cells

end QGCT.Gap.Tuple