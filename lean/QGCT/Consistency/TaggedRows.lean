module

public import QGCT.Consistency.ColumnIndex
public import QGCT.Consistency.Persistent

/-!
# Exponentially many errors are needed to disable one tag

Each distinct negative address comes with its entire column of
positive comparisons. A corrupt answer at any comparison discards
only that column. Prepending the witness tag preserves canonical
width two and distinguishes all the tagged error sets.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Messages

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}


open QGCT.Consistency.Fragment (InClass)

variable {u v : BitString r} {E : Finset Word} {L : Word → Word} {i l : Name d}

def Canonical (x : Word) :=
  encCNF (formula x) = x ∧ ∀ C ∈ formula x, C ≠ [] ∧ C.length ≤ 2

theorem Canonical.tag (h : Canonical x) (u : BitString r) : Canonical (Locks.code u ++ x) := by
  unfold Canonical
  rw [Locks.code,Relay.read_prefix,concat,h.1]
  refine ⟨rfl,?_⟩
  intro C hc
  rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    simp [pin]
  exact h.2 _ hc

theorem canonical (u : BitString r) (p : ℕ) (i l : Name d) :
    Canonical (entry (Locks.code u ++ top) p i l) := by
  have h : Canonical (entry top p i l) := block_width (i := i) (l := l) (p := p) (by simp [block])
  simpa [entry,List.append_assoc] using h.tag u

def errors (E : Finset Word) (u : BitString r) := E.filter (InClass u)

def stripped (E : Finset Word) (u : BitString r) :=
  (errors E u).image (fun x => x.drop (extent r))

theorem counted (E : Finset Word) (U : Finset (BitString r)) :
    ∑ u ∈ U, (stripped E u).card ≤ E.card := by
  have he : (↑U : Set (BitString r)).PairwiseDisjoint (errors E) := by
    intro u _ v _ hne
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact hne (Fragment.unique (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  refine (sum_le_sum (fun u _ => show (stripped E u).card ≤ (errors E u).card from
    card_image_le)).trans ?_
  rw [← card_biUnion he]
  exact card_le_card fun _ hx => by
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hu).1

theorem retained (hu : x ∉ stripped E u) : Locks.code u ++ x ∉ E := by
  intro h
  exact hu (mem_image.mpr ⟨_,mem_filter.mpr ⟨h,x,rfl⟩,by rw [← Locks.code_size u,List.drop_left]⟩)

structure Rivals (L : Word → Word) (n : ℕ) (E : Finset Word) (u : BitString r)
    (x y : Word) : Prop where
  left : InClass u x
  right : InClass u y
  can : Canonical x
  can' : Canonical y
  size : x.length = n
  neg : negative n y
  good : x ∈ Prefix.sat.language
  free : x ∉ E
  free' : y ∉ E
  equal : L x = L y

def lit (L : Word → Word) (n r : ℕ) (E : Finset Word) :=
  univ.filter fun u : BitString r => ∃ x y, Rivals L n E u x y

theorem rivals (ha : extent r+80+span d p = n) (hd : r.size+3 ≤ d) (hi : i ≠ l)
    (hu : l ∉ damaged (stripped E u) p univ)
    (he : L (entry (Locks.code u ++ top) p i l) = L (entry (Locks.code u ++ top) p l l)) :
    u ∈ lit L n r E := by
  have hm (j : Name d) : entry (Locks.code u ++ top) p j l = Locks.code u ++ entry top p j l :=
    by simp [entry,List.append_assoc]
  have hf (j : Name d) : entry (Locks.code u ++ top) p j l ∉ E := by
    rw [hm]
    exact retained fun h => hu (mem_filter.mpr
      ⟨mem_univ _,j,_,h,by simp [block]⟩)
  exact mem_filter.mpr ⟨mem_univ _,_,_,⟨⟨_,hm i⟩,⟨_,hm l⟩,canonical _ _ _ _,canonical _ _ _ _,
    (span_locked u p i l).trans ha,⟨(span_locked u p l l).trans ha,
      fun hy => (compared u hd p l l).mp hy rfl⟩,(compared u hd p i l).mpr hi,hf i,hf l,he⟩⟩

end QGCT.Consistency.Messages
