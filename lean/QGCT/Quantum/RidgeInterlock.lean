module

public import QGCT.Quantum.RidgeScreen
public import QGCT.Quantum.SpireMuted

/-!
# A single-coordinate route concealed by a two-gate comparator
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x y z : BitString n} {g h q v : Fin C.size} {b : Bool}
    {H : Finset (Fin C.size)} {d : ℕ} {t l : Fin C.size}

open scoped Classical

/-- A screened set of gates with two distinguished inputs. Its exits are
a gate on i and a pair of gates on j sharing a common earlier signal.
The first gate has an operand v preceding every reader of both inputs. -/
structure Interlock (D : Frame C A π) (k d : ℕ) (i j : Fin n) (v : Fin C.size) where
  inside : Finset (Fin C.size)
  first : Fin C.size
  low : Fin C.size
  high : Fin C.size
  source : Fin C.size
  control : Bool
  left : Bool
  right : Bool
  active : ({i,j} : Finset _) ⊆ D.active
  cheap : ∀ t ∈ ({i,j} : Finset _), D.expense (.input t) ≤ k
  cost : ∀ g ∈ inside, D.expense (.gate g) ≤ k
  small : inside.card ≤ d
  ne : i ≠ j
  before : ∀ t ∈ ({i,j} : Finset _), ∀ g ∈ D.readers (.input t), v < g
  after : ∀ g ∈ D.readers (.input j), source < g
  main : D.Pair first control (.input i) (.gate v)
  a : D.Pair low left (.input j) (.gate source)
  b : D.Pair high right (.input j) (.gate source)
  enters : D.marks {i,j} ⊆ inside ∪ {first,low,high}
  closed : ∀ g ∈ inside, D.exits g ⊆ inside ∪ {first,low,high}
  out : D.out ∉ inside
  paid : v ∈ D.mass

namespace Interlock

variable (a : D.Interlock k d i j v)

def pins (a : D.Interlock k d i j v) :=
  D.screenPins {i,j} a.inside {a.first,a.low,a.high}

include a

lemma free : Disjoint a.pins D.active := D.screenPins_free _ _ _

lemma within (ha : D.aligned) : a.pins ⊆ A := screenPins_allowed ha

lemma fee (hp : D.Bound P) : a.pins.card ≤ (2+d)*(k*P)+3*P := by
  have hh : ({a.first,a.low,a.high} : Finset _).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)
  exact (screenPins_card (H:={a.first,a.low,a.high}) hp a.cheap a.cost).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add card_le_two a.small))
      (Nat.mul_le_mul_right _ hh))

lemma still (px : π x) (py : π y) (hv : Varies x y {i,j})
    (hx : Fixed x D.z a.pins) : sig C v x = sig C v y := by
  by_contra hn
  obtain ⟨l,hl,q,hq,h,_⟩ := D.earliestOn px py a.active hv
    (fun _ h => screenPins_lock hx h) (D.prior _ _ (feeds a.main.right)).1 hn
  exact (a.before _ hl _ hq).not_ge h

lemma constant (px : π x) (py : π y) (hv : Varies x y {j})
    (hx : Fixed x D.z a.pins) : sig C a.source x = sig C a.source y := by
  have ha : ({j} : Finset _) ⊆ D.active := singleton_subset_iff.mpr (a.active (by simp))
  by_contra hn
  obtain ⟨l,hl,q,hq,h,_⟩ := D.earliestOn px py ha hv
    (fun _ h => screenPins_lock hx (mem_insert_of_mem h)) (D.prior _ _ (feeds a.a.right)).1 hn
  rw [mem_singleton.mp hl] at hq
  exact (a.after _ hq).not_ge h

end Interlock

end QGCT.Quantum.Residual.Frame
