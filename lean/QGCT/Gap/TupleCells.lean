module

public import QGCT.Gap.TupleTerminalFloor

/-!
# Balanced partitions on every data slice

Translate the address by the same old value at each bit.
Every address cell contains exactly one row above every old
point. Toggling the address permutes these cells transitively
and every single cell contains the old truth table as a section.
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


def flip (b : Bool) (a : BitString k) : BitString k := fun i => a i ^^ b

def toggle (a : BitString k) (n : ℕ) (z : BitString (n+k)) : BitString (n+k) :=
  Fin.append (z ∘ Fin.castAdd k) (fun i => z (Fin.natAdd n i) ^^ a i)

def channel (f : BooleanFunction n) (k : ℕ) (z : BitString (n+k)) : BitString k :=
  flip (f (z ∘ Fin.castAdd k)) (z ∘ Fin.natAdd n)

def cell (f : BooleanFunction n) (w : BitString k) : BooleanFunction (n+k) :=
  fun z => decide (channel f k z = w)

def cells (f : BooleanFunction n) (k : ℕ) := Set.range (cell (k:=k) f)

@[simp] theorem flip_self (b : Bool) (w : BitString k) : flip b (flip b w) = w := by
  funext i
  simp [flip]

@[simp] theorem channel_append (f : BooleanFunction n) (x : BitString n) (y : BitString k) :
    channel f k (Fin.append x y) = flip (f x) y := by
  have hl : Fin.append x y ∘ Fin.castAdd k = x := funext (Fin.append_left x _)
  have hr : Fin.append x y ∘ Fin.natAdd n = y := funext (Fin.append_right x _)
  rw [channel,hl,hr]

theorem accepts (f : BooleanFunction n) (x : BitString n) (y w : BitString k) :
    cell f w (Fin.append x y) = true ↔ y = flip (f x) w := by
  rw [cell,decide_eq_true_eq,channel_append]
  exact ⟨fun h => (flip_self _ _).symm.trans (congrArg _ h),
    fun h => by rw [h,flip_self]⟩

theorem one (f : BooleanFunction n) (x : BitString n) (w : BitString k) :
    ∃! y, cell f w (Fin.append x y) = true :=
  ⟨_,(accepts _ _ _ _).mpr rfl,fun _ => (accepts _ _ _ _).mp⟩

theorem unique (f : BooleanFunction n) (z : BitString (n+k)) :
    ∃! w : BitString k, cell f w z = true :=
  ⟨channel f k z,by simp [cell],fun w h => (of_decide_eq_true h).symm⟩

theorem partition (f : BooleanFunction n) (k : ℕ) : Sparse.Thin (cells f k) 1 := by
  intro z
  have hi : {g ∈ cells f k | g z = true} ⊆ {cell f (channel f k z)} := by
    rintro _ ⟨⟨w,rfl⟩,h⟩
    rw [show w = channel f k z from (of_decide_eq_true h).symm]
    rfl
  exact (Set.ncard_mono hi).trans (Set.ncard_singleton _).le

theorem transitive (f : BooleanFunction n) (w a : BitString k) :
    cell f w ∘ toggle (fun i => a i ^^ w i) n = cell f a := by
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,cell,toggle,decide_eq_true_eq,channel_append]
  simp only [channel,funext_iff,flip,Function.comp_apply]
  apply forall_congr'
  intro i
  generalize z (Fin.natAdd n i) = u
  generalize f (z ∘ Fin.castAdd k) = b
  generalize a i = v
  generalize w i = t
  cases u <;> cases b <;> cases v <;> cases t <;> decide

theorem section_eq (f : BooleanFunction n) (w : BitString k) (hk : 0 < k) :
    cell f w ∘ (fun x => Fin.append x (flip true w)) = f := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply,accepts]
  cases f x
  · have hi : flip true w ≠ flip false w := by
      intro h
      have he := congrFun h ⟨0,hk⟩
      simp [flip] at he
    simp [hi]
  simp

theorem distinct (f : BooleanFunction n) (k : ℕ) :
    Function.Injective (cell (k:=k) f) := by
  intro a b he
  obtain ⟨y,hy,_⟩ := one f (fun _ => false) a
  have hh := hy
  rw [he] at hh
  exact (of_decide_eq_true hy).symm.trans (of_decide_eq_true hh)

theorem size (f : BooleanFunction n) (k : ℕ) : (cells f k).ncard = 2^k := by
  rw [cells,Set.ncard_range_of_injective (distinct _ _),Nat.card_eq_fintype_card,rows]

end Cells

end QGCT.Gap.Tuple