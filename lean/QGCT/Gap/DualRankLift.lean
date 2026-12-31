module

public import QGCT.Gap.ProfileRelative

/-!
# Preparing a pool on one side of a symmetric rank bound

A rank whose sum with its reflected rank stays strictly on one side
of H extends to a rank bounded by H on a self-dual extension. A
single choice of the control bit therefore prepares the whole pool.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n H k : ℕ} {S : Pool n} {r : BitString n → ℕ} {a : Bool}

def orientedRank (a : Bool) (H : ℕ) (r : BitString n → ℕ) (x : BitString (n+1)) :=
  if x 0 = a then r (lowerBits x) else H-r (mirror (lowerBits x))

def OnSide (a : Bool) (H : ℕ) (r : BitString n → ℕ) : Prop :=
  ∀ x, if a then H < r x + r (mirror x) else r x + r (mirror x) < H

theorem orientedRank_le (a : Bool) (hb : ∀ x, r x ≤ H) (x) : orientedRank a H r x ≤ H := by
  unfold orientedRank
  split
  · exact hb _
  exact Nat.sub_le _ _

theorem orientedRank_order (hm : Monotone r) (hb : ∀ x, r x ≤ H) (hs : OnSide a H r)
    {x y : BitString (n+1)} (h : x ≤ y) :
    orientedRank a H r x ≤ orientedRank a H r y ∧
      (orientedRank a H r x = orientedRank a H r y → x 0 = y 0) := by
  have he : lowerBits x ≤ lowerBits y := fun i => h i.succ
  have h₁ := hm he
  have h₂ := hm (mirror_le he)
  have hx := hs (lowerBits x)
  have hy := hs (lowerBits y)
  have hl := hb (mirror (lowerBits x))
  have hu := hb (mirror (lowerBits y))
  have hv := Bool.le_iff_imp.mp (h 0)
  cases a <;> cases ex : x 0 <;> cases ey : y 0 <;>
    simp [orientedRank,ex,ey] at hx hy hv ⊢ <;> omega

theorem orientedRank_fits (hm : Monotone r) (hb : ∀ x, r x ≤ H) (hs : OnSide a H r)
    (ht : RankFits r S) : RankFits (orientedRank a H r) (dualSystem a S) := by
  intro x y h he
  have hu := (orientedRank_order hm hb hs h).2 he
  have hx : lowerBits x ≤ lowerBits y := fun i => h i.succ
  rintro _ ⟨f,hf,rfl⟩
  by_cases hy : y 0 = a
  · simp only [orientedRank,dualWire,hu,hy,ite_true] at he ⊢
    exact ht _ _ hx he f hf
  simp only [orientedRank,dualWire,hu,hy,ite_false,Bool.not_eq_true'] at he ⊢
  have hl := hb (mirror (lowerBits x))
  have hv := hb (mirror (lowerBits y))
  have hw := ht _ _ (mirror_le hx) (by omega) f hf
  exact fun h₁ => Bool.eq_false_iff.mpr fun h₂ => Bool.false_ne_true (h₁.symm.trans (hw h₂))

theorem orientedCost (hm : Monotone r) (hb : ∀ x, r x ≤ H) (hs : OnSide a H r)
    (ht : RankFits r S) (hk : H < 2^k) : profileCost 2 S ≤ 1+k := by
  apply (dualSystem_upper a S).trans
  apply Nat.add_le_add_left
  rw [inversions,Nat.clog_le_iff_le_pow (by decide)]
  have hr : IsDescentRank id (panel (dualSystem a S)) (orientedRank a H r) :=
    ⟨fun _ _ h => (orientedRank_order hm hb hs h).1,
      fun _ _ h he => panel_le.mpr (orientedRank_fits hm hb hs ht _ _ h he)⟩
  exact (decrease_le_of_descentRank hr (orientedRank_le a hb)).trans_lt hk

abbrev rankPool (r : BitString n → ℕ) := partitionPool r ∅

theorem rankPool_fits (r : BitString n → ℕ) : RankFits r (rankPool r) :=
  fun x y h he _ hf => hf x y h (Or.inl he)

theorem rankPool_constants (r : BitString n → ℕ) : HasConstants (rankPool r) :=
  fun _ _ _ _ _ => id

theorem rankPool_precedes (hm : Monotone r) {x y : BitString n} (h : precedes (rankPool r) x y) :
    x ≤ y ∧ r x = r y := by
  obtain ⟨hx,he⟩ := partition_order hm (fun _ h => (Set.notMem_empty _ h).elim) h
  exact ⟨hx,by simpa using he⟩

end QGCT.Gap.Slices
