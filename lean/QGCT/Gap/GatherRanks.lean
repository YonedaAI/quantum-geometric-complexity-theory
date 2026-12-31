module

public import QGCT.Gap.ProfileGather

/-!
# Rank schedules omitting disjoint blocks

There are 32q downward jumps on a branch. The q schedules retain
different groups of eight odd jumps in just one rank. Every other
odd jump advances both ranks. Five early even jumps replace missing
odd ones. The first of these survives both schedules.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.ManyCopies

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {q j k w t : ℕ} {i a : Fin q}

def stage (q w : ℕ) := min (w/2) (32*q)

def odds (j : ℕ) := (j+1)/2

def fixed (j : ℕ) := (odds j+1)/2

def flexible (j : ℕ) := odds j/2

def trim (j : ℕ) := if j < 2 then 0 else fixed j

def block (i : Fin q) (j : ℕ) := min (flexible j-8*i.val) 8

def retained (i : Fin q) (j : ℕ) := odds j - block i j

def early (i : Fin q) (j : ℕ) := retained i j + min (j/2) 5

def late (j : ℕ) := 2+j-min (j/2-1) 4

def pulse (q w : ℕ) := decide (w < 64*q ∧ w%2 = 1)

def repairBit (j : ℕ) := 1-j%2

theorem retained_mono (i : Fin q) : Monotone (retained i) := by
  intro j k h
  simp only [retained,block,flexible,odds]
  omega

theorem early_mono (i : Fin q) : Monotone (early i) :=
  fun _ _ h => Nat.add_le_add (retained_mono i h)
    (min_le_min_right _ (Nat.div_le_div_right h))

theorem late_mono : Monotone late := by intro j k h; unfold late; omega

theorem early_bound (i : Fin q) (h : j ≤ 32*q) : early i j ≤ 16*q-3 := by
  apply (early_mono i h).trans
  simp only [early,retained,block,flexible,odds]
  omega

theorem late_bound (hq : 0 < q) (h : j ≤ 32*q) : 2 ≤ late j ∧ late j ≤ 32*q-2 := by
  unfold late
  omega

theorem early_start (i : Fin q) : early i 0 = 0 := by
  simp [early,retained,block,flexible,odds]

theorem same_stage (i : Fin q) (h : j ≤ k) (he : early i j = early i k)
    (hl : late j = late k) : j = k := by
  have hm := retained_mono i h
  unfold early at he
  unfold late at hl
  omega

theorem retained_block (hi : a ≠ i) (h : retained i j = retained i k) :
    block a j = block a k := by
  have he : a.val ≠ i.val := fun he => hi (Fin.ext he)
  simp only [retained,block,flexible] at h ⊢
  omega

theorem block_equal (hi : a ≠ i) (h : j ≤ k)
    (he : early i j = early i k ∨ late j = late k) : block a j = block a k := by
  rcases he with he | he
  · apply retained_block hi
    have hm := retained_mono i h
    unfold early at he
    omega
  unfold late at he
  have hm : odds j = odds k := by unfold odds; omega
  simp only [block,flexible,hm]

theorem fixed_equal (i : Fin q) (h : j ≤ k)
    (he : early i j = early i k ∨ late j = late k) : fixed j = fixed k := by
  rcases he with he | he
  · have hm := retained_mono i h
    unfold early at he
    have hh : retained i j = retained i k := by omega
    simp only [retained,block,flexible,fixed] at hh ⊢
    omega
  unfold late at he
  unfold fixed odds
  omega

theorem trim_equal (i : Fin q) (h : j ≤ k)
    (he : early i j = early i k ∨ late j = late k) : trim j = trim k := by
  have hf := fixed_equal i h he
  have hm := retained_mono i h
  unfold early late at he
  unfold trim
  split_ifs <;> omega

theorem flexible_le_of_blocks (hj : j ≤ 32*q)
    (he : ∀ a : Fin q, block a j = block a k) : flexible j ≤ flexible k := by
  by_contra! h
  have hu : flexible j ≤ 8*q := by unfold flexible odds; omega
  let a : Fin q := ⟨flexible k/8,by omega⟩
  specialize he a
  simp only [block,a] at he
  omega

theorem odds_equal (hj : j ≤ 32*q) (hk : k ≤ 32*q)
    (hf : fixed j = fixed k) (he : ∀ a : Fin q, block a j = block a k) : odds j = odds k := by
  have hh := le_antisymm (flexible_le_of_blocks hj he)
    (flexible_le_of_blocks hk fun a => (he a).symm)
  unfold flexible at hh
  unfold fixed at hf
  omega

def repairPair (j : ℕ) := (j+3)%4

def repairTrim (j : ℕ) := if j < 2 then j else repairPair j

theorem pair_order (h : j ≤ k) (he : fixed j = fixed k) :
    repairPair j ≤ repairPair k ∧ (repairPair j = repairPair k → j = k) := by
  unfold fixed odds at he
  unfold repairPair
  omega

theorem trim_order (h : j ≤ k) (he : trim j = trim k) :
    repairTrim j ≤ repairTrim k ∧ (repairTrim j = repairTrim k → j = k) := by
  unfold trim fixed odds at he
  unfold repairTrim repairPair
  split_ifs at he ⊢ <;> omega

theorem repair_order (h : j ≤ k) (he : odds j = odds k) :
    repairBit j ≤ repairBit k ∧ (repairBit j = repairBit k → j = k) := by
  unfold odds at he
  unfold repairBit
  omega

theorem stage_mono (q : ℕ) : Monotone (stage q) :=
  fun _ _ h => min_le_min_right _ (Nat.div_le_div_right h)

theorem pulse_mono (h : w ≤ t) (he : stage q w = stage q t) :
    pulse q w = true → pulse q t = true := by
  unfold stage at he
  simp only [pulse,decide_eq_true_eq]
  omega

theorem early_pair (i : Fin q) (w t : ℕ) :
    early i (stage q w) + early i (stage q t) < 32*q-1 := by
  have := i.isLt
  have hu := early_bound i (min_le_right (w/2) (32*q))
  have hv := early_bound i (min_le_right (t/2) (32*q))
  unfold stage
  omega

theorem late_pair (hq : 0 < q) (h : 128*q ≤ w+t) :
    32*q-1 < late (stage q w) + late (stage q t) := by
  have hu := (late_bound hq (min_le_right (w/2) (32*q))).1
  have hv := (late_bound hq (min_le_right (t/2) (32*q))).1
  unfold stage
  by_cases hw : 64*q ≤ w
  · rw [min_eq_right (by omega : 32*q ≤ w/2)]
    unfold late at *
    omega
  rw [min_eq_right (by omega : 32*q ≤ t/2)]
  unfold late at *
  omega

end QGCT.Gap.Slices.ManyCopies
