module

public import QGCT.Quantum.ResidualStage

/-!
# Inputs away from the last edits and unbypassed aliases
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

/-- Maximality for payments of four or more gates per assignment. -/
def full (D : Frame C A π) (P : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size)) : Prop :=
  ∀ X' Y' Z' H' z', D.Batch P X' Y' Z' H' z' → Disjoint X X' → Disjoint Y Y' →
    4*X'.card ≤ H'.card → H' = ∅

lemma sealed.full (a : D.sealed P X Y) : D.full P X Y :=
  fun _ _ _ _ _ h hx hy _ => a _ _ _ _ _ h hx hy

structure Rules (D : Frame C A π) (P : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size)) : Prop where
  standard : D.standard
  aligned : D.aligned
  bound : D.Bound P
  pack : D.full P X Y

def exits (D : Frame C A π) (g : Fin C.size) :=
  D.readers (.gate g)

lemma feeds (hg : h ∈ D.exits g) : Wire.gate g ∈ (D.form h).deps := (mem_filter.mp hg).2

lemma live_exit (hg : h ∈ D.exits g) : h ∈ D.live := (mem_filter.mp hg).1

lemma exit_lt (hg : h ∈ D.exits g) : g < h := (D.prior _ _ (feeds hg)).2

def damaged (D : Frame C A π) (Y : Finset (Fin C.size)) :=
  insert D.out (D.waste ∪ Y)

def only (D : Frame C A π) (g : Fin C.size) :=
  if h : (D.exits g).Nonempty then (D.exits g).min' h else D.out

def danger (D : Frame C A π) (Y : Finset (Fin C.size)) :=
  D.damaged Y ∪ (D.damaged Y).image D.only

def around (D : Frame C A π) (Y : Finset (Fin C.size)) :
    ℕ → Finset (Fin C.size)
  | 0 => D.danger Y
  | d+1 => D.around Y d ∪ (D.around Y d).biUnion D.parents

lemma around_card (D : Frame C A π) (Y : Finset (Fin C.size)) (d : ℕ) :
    (D.around Y d).card ≤ 3^d*(D.danger Y).card := by
  induction d with
  | zero => simp [around]
  | succ d ih =>
    have h₁ := Scope.Masking.Anchors.union_cost (S:=D.around Y d) (v:=D.parents)
      (fun t _ => D.parents_card t)
    rw [around,pow_succ',mul_assoc]
    exact (card_union_le _ _).trans ((show (D.around Y d).card +
      ((D.around Y d).biUnion D.parents).card ≤ 3*(D.around Y d).card by omega).trans
        (Nat.mul_le_mul_left _ ih))

def selected (D : Frame C A π) (k : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size)) :=
  D.active \ (X ∪ D.costly k ∪ (D.around Y 5).biUnion D.inputs)

lemma selected_count (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :
    D.active.card ≤ (D.selected k X Y).card + (D.costly k).card +
      972*(D.pressure X Y + 1) := by
  have hd : (D.damaged Y).card ≤ D.waste.card + Y.card + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have he : (D.danger Y).card ≤ (D.damaged Y).card + (D.damaged Y).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have ht := D.around_card Y 5
  norm_num at ht
  have hi := Scope.Masking.Anchors.union_cost (S:=D.around Y 5) (v:=D.inputs)
    (fun t _ => D.input_card t)
  have hx := card_union_le X (D.costly k)
  have hu := card_union_le (X ∪ D.costly k) ((D.around Y 5).biUnion D.inputs)
  have h : D.active.card ≤ (D.selected k X Y).card +
    (X ∪ D.costly k ∪ (D.around Y 5).biUnion D.inputs).card := card_le_card_sdiff_add_card
  unfold pressure
  omega

structure Clear (D : Frame C A π) (Y : Finset (Fin C.size))
    (g : Fin C.size) : Prop where
  mass : g ∈ D.mass
  out : g ≠ D.out
  free : g ∉ Y

structure Safe (D : Frame C A π) (Y : Finset (Fin C.size))
    (d : ℕ) (g : Fin C.size) : Prop where
  live : g ∈ D.live
  far : g ∉ D.around Y d

variable {d : ℕ}

lemma Safe.step (hg : D.Safe Y (d+1) g) (hh : h ∈ D.exits g) : D.Safe Y d h := by
  refine ⟨live_exit hh,?_⟩
  intro e
  have := hg.far
  rw [around] at this
  exact this (mem_union_right _ (mem_biUnion.mpr
    ⟨_,e,mem_filter.mpr ⟨mem_univ _,feeds hh⟩⟩))

lemma Safe.shorter (hg : D.Safe Y (d+1) g) : D.Safe Y d g := by
  refine ⟨hg.live,?_⟩
  intro e
  exact hg.far (by rw [around];exact mem_union_left _ e)

lemma Safe.away (hg : D.Safe Y d g) : g ∉ D.danger Y := by
  induction d with
  | zero => exact hg.far
  | succ d ih => exact ih hg.shorter

lemma off_damage (hl : g ∈ D.live) (h : g ∉ D.damaged Y) : D.Clear Y g := by
  simp only [damaged,waste,mem_insert,mem_union,mem_sdiff,hl,not_or] at h
  exact ⟨by tauto,h.1,h.2.2⟩

lemma Safe.clear (hg : D.Safe Y d g) : D.Clear Y g :=
  off_damage hg.live fun h => hg.away (mem_union_left _ h)

lemma Safe.private (hg : D.Safe Y d g) (hh : D.exits h = {g}) : D.Clear Y h := by
  have he : g ∈ D.exits h := hh.symm ▸ mem_singleton_self _
  refine off_damage (D.prior _ _ (feeds he)).1 ?_
  intro e
  exact hg.away (mem_union_right _ (mem_image.mpr ⟨h,e,by simp [only,hh]⟩))

lemma active_selected (hi : i ∈ D.selected k X Y) : i ∈ D.active := (mem_sdiff.mp hi).1

lemma unassigned (hi : i ∈ D.selected k X Y) : i ∉ X :=
  fun h => (mem_sdiff.mp hi).2 (mem_union_left _ (mem_union_left _ h))

lemma affordable (hi : i ∈ D.selected k X Y) : D.expense (.input i) ≤ k := by
  by_contra! h
  exact (mem_sdiff.mp hi).2 (mem_union_left _ (mem_union_right _
    (mem_filter.mpr ⟨active_selected hi,h⟩)))

lemma safe_reader (hi : i ∈ D.selected k X Y) (hg : g ∈ D.readers (.input i)) :
    D.Safe Y 5 g :=
  ⟨(mem_filter.mp hg).1,fun he => (mem_sdiff.mp hi).2 (mem_union_right _
    (mem_biUnion.mpr ⟨g,he,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2⟩⟩))⟩

end Frame

end QGCT.Quantum.Residual
