module

public import QGCT.Consistency.Sections

/-!
# Only mixed labels carry a query charge

The weighted bound can ignore all labels seen only on negatives.
It counts each mixed label once, even when several positive
suffixes or several negative samples realize that label.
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


variable {α : Type*} [Fintype α] {L : Word → α} {q' : α → ℕ}

def exposed (L : Word → α) (m r : ℕ) :=
  (liable L (Master.length m r)).biUnion (block L m r)

theorem Supports.exposed_le (h : Supports L (Master.length m r) q') (hr : r ≤ 2^m) :
    (exposed L m r).card ≤ energy L (Master.length m r) q' :=
  card_biUnion_le.trans (sum_le_sum fun _ ha => h.block_le hr (mem_inter.mp ha).1)

theorem restricts (hr : r ≤ 2^m) (hu : tag ∉ exposed L m r) :
    Master.Recovers (avoid L (Master.length m r)) m tag false := by
  intro x hx
  simp only [avoid,Bool.not_eq_false,decide_eq_true_eq]
  constructor
  · intro hp hd
    have hl : L (Master.stamp m tag ++ x) ∈ positive L (Master.length m r) :=
      mem_filter.mpr ⟨mem_univ _,_,Master.size _ hr hx,(Master.transparent _ hx).mpr hp,rfl⟩
    exact hu (mem_biUnion.mpr ⟨_,mem_inter.mpr ⟨hd,hl⟩,
      mem_filter.mpr ⟨mem_univ _,x,hx,hp,rfl⟩⟩)
  intro hg
  by_contra hn
  exact hg (mem_filter.mpr ⟨mem_univ _,_,Master.size _ hr hx,
    mt (Master.transparent _ hx).mp hn,rfl⟩)

def decodePrice (L : Word → α) (n : ℕ) :=
  Centered.excess (Master.language (avoid L n)) n

theorem unexposed (hr : r ≤ 2^m) (ht : (exposed L m r).card < 2^r) :
    Centered.excess Prefix.sat.language m ≤ decodePrice L (Master.length m r) + 2 := by
  obtain ⟨u,_,he'⟩ := not_subset.mp (show ¬ univ ⊆ exposed L m r by
    intro hsub
    have := card_le_card hsub
    rw [card_univ,BitString.card] at this
    omega)
  let z := Master.stamp m u
  let f := avoid L (Master.length m r)
  let g := (Master.language f).slice (z.length+m)
  have hh : Prefix.sat.language.slice m = fun x => g (substitute (Master.wire z m) x) := by
    funext x
    unfold g
    rw [Master.slice_value]
    simp [Language.slice,restricts hr he' _ List.length_ofFn,f,z]
  rw [Centered.excess_eq,hh]
  apply (complexity_substitute_le (Master.wire z m) g).trans
  have hz : z.length+m = Master.length m r :=
    congrArg (·+m) (Master.code_size u hr)
  unfold g decodePrice
  rw [hz,Centered.excess_eq]

theorem Supports.recover_all (h : Supports L (Master.length m r) q') (hr : r ≤ 2^m)
    (ht : energy L (Master.length m r) q' < 2^r) :
    Centered.excess Prefix.sat.language m ≤ decodePrice L (Master.length m r) + 2 :=
  unexposed hr ((h.exposed_le hr).trans_lt ht)

end QGCT.Consistency.Signals
