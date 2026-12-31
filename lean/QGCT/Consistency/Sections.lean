module

public import QGCT.Consistency.Visible

/-!
# Recovering an entire raw SAT table by prefix restriction

Use names beyond the support of every suffix of length m.
The same weighted query obstruction holds with this longer
prefix, now ensuring recovery even for arbitrary unmodified
suffixes, including malformed ones.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Signals

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Fragment QGCT.Consistency.Pruning Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}

variable {G : Word → BitString k} {tag : BitString r} {t : ℕ}


open QGCT.Sight
variable {α : Type*} [Fintype α] {L : Word → α} {q' : α → ℕ}

def block (L : Word → α) (m r : ℕ) (a : α) :=
  univ.filter fun u : BitString r => ∃ x : Word, x.length = m ∧
    x ∈ Prefix.sat.language ∧ L (Master.stamp m u ++ x) = a

theorem Supports.block_le (h : Supports L (Master.length m r) q') (hr : r ≤ 2^m)
    {a : α} (hd : a ∈ negative L (Master.length m r)) :
    (block L m r a).card ≤ 36*(q' a)^2 := by
  obtain ⟨y,hy,hn,he⟩ := (mem_filter.mp hd).2
  let A := block L m r a
  have hu (u : ↥A) : ∃ x : Word, x.length = m ∧
      x ∈ Prefix.sat.language ∧ L (Master.stamp m u.val ++ x) = a :=
    (mem_filter.mp u.property).2
  choose x hx hp hf using hu
  obtain ⟨Z,inst,D,ht,hh⟩ := h a
  have off (w) : Relay.row (Master.length m r) y w = false :=
    Bool.eq_false_iff.mpr fun h => hn ((Relay.row_iff hy).mpr ⟨w,h⟩)
  have hc := obstruction D (Relay.row _ y)
    (fun i : ↥A => Relay.row _ (Master.stamp m i.val ++ x i)) off
    (fun _ _ _ hi hj => Subtype.ext (Master.disjoint hi hj))
    ((hh _ hy he).2 hn) (fun i => (hh _ (Master.size _ hr (hx i)) (hf i)).1
      ((Master.transparent _ (hx i)).mpr (hp i)))
  rw [Fintype.card_coe] at hc
  exact hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))

def avoid (L : Word → α) (n : ℕ) (x : Word) := decide (L x ∉ negative L n)

def positive (L : Word → α) (n : ℕ) :=
  univ.filter fun a => ∃ x : Word, x.length = n ∧ x ∈ Prefix.sat.language ∧ L x = a

def liable (L : Word → α) (n : ℕ) := negative L n ∩ positive L n

def clear (L : Word → α) (n : ℕ) := positive L n \ negative L n

def energy (L : Word → α) (n : ℕ) (q : α → ℕ) :=
  ∑ a ∈ liable L n, 36 * (q a)^2

theorem mem_clear {x : Word} (hx : x.length = n) :
    L x ∈ clear L n ↔ L x ∉ negative L n := by
  refine ⟨fun h => (mem_sdiff.mp h).2,fun h => mem_sdiff.mpr ⟨?_,h⟩⟩
  have hp : x ∈ Prefix.sat.language := by
    by_contra hn
    exact h (mem_filter.mpr ⟨mem_univ _,x,hx,hn,rfl⟩)
  exact mem_filter.mpr ⟨mem_univ _,x,hx,hp,rfl⟩

theorem clear_subset (L : Word → α) (n : ℕ) : clear L n ⊆ positive L n := sdiff_subset

theorem energy_const (L : Word → α) (n t : ℕ) :
    energy L n (fun _ => t) = (liable L n).card * (36*t^2) := by
  rw [energy,sum_const,smul_eq_mul]

theorem minority_energy (L : Word → α) (n t : ℕ) :
    energy L n (fun _ => t) ≤ min (negative L n).card (positive L n).card * (36*t^2) := by
  rw [energy_const]
  exact Nat.mul_le_mul_right _ (le_min (card_le_card inter_subset_left)
    (card_le_card inter_subset_right))

end QGCT.Consistency.Signals
