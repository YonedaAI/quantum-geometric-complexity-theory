module

public import QGCT.Gap.TupleCrossingLabels

/-!
# Reindexing the remaining labels into a smaller complete decoder

The two ordered classes are encoded into pairs among the
first H groups. The labels already present use only later
groups. Hence no vertices of the later groups need to be
constructed.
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


namespace Crossing

open Edges (Pair Scheme arity tag part)

variable {g G H : ℕ}

variable {u v : BitString (arity g d)} {i j : Fin G} {s b c : Bool}

variable {P : Plan g G}


abbrev Tail (G H : ℕ) := Bool × Pair G ↪ Pair H

def low (G : ℕ) (p : Pair H) : Pair (H+G) :=
  ⟨(p.val.1.castAdd G,p.val.2.castAdd G),p.property⟩

def high (H : ℕ) (p : Pair G) : Pair (H+G) :=
  ⟨(Fin.natAdd H p.val.1,Fin.natAdd H p.val.2),Nat.add_lt_add_left p.property H⟩

theorem low_injective (G : ℕ) : Function.Injective (low (H:=H) G) := by
  intro p q h
  have he := congrArg Subtype.val h
  simp [low] at he
  exact Subtype.ext (Prod.ext he.1 he.2)

theorem high_injective (H : ℕ) : Function.Injective (high (G:=G) H) := by
  intro p q h
  have he := congrArg Subtype.val h
  simp [high] at he
  exact Subtype.ext (Prod.ext he.1 he.2)

theorem separate (p : Pair H) (q : Pair G) : low G p ≠ high H q := by
  intro h
  have he := congrArg (fun p : Pair (H+G) => p.val.1.val) h
  change p.val.1.val = H + q.val.1.val at he
  omega

def code (Q : Tail G H) (v : Mode × Pair G) : Pair (H+G) :=
  match v.1 with
  | none => high H v.2
  | some b => low G (Q (b,v.2))

theorem code_injective (Q : Tail G H) : Function.Injective (code Q) := by
  rintro ⟨_|a,p⟩ ⟨_|b,q⟩ he
  · exact Prod.ext rfl (high_injective H he)
  · exact (separate _ _ he.symm).elim
  · exact (separate _ _ he).elim
  have hh := Q.injective (low_injective G he)
  have ht := congrArg (fun z : Bool × Pair G => (some z.1,z.2)) hh
  exact ht

def scheme (P : Plan g G) (Q : Tail G H) : Scheme g (H+G) :=
  P.trans ⟨code Q,code_injective Q⟩

theorem small_group (P : Plan g G) (Q : Tail G H) (hv : mode P v ≠ none) (b : Bool) :
    ∃ i : Fin H, Edges.group (scheme P Q) (tag v) b = i.castAdd G := by
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hv
  have he : scheme P Q (tag v) = low G (Q (a,pair P v)) := by
    change code Q (P (tag v)) = _
    rw [code,show (P (tag v)).1 = some a from ha]
    rfl
  rw [Edges.group,he]
  cases b <;> exact ⟨_,rfl⟩

end Crossing

end Cells

end QGCT.Gap.Tuple