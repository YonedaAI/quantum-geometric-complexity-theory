module

public import QGCT.Gap.GatherRanks

/-!
# Complementary branches for an arbitrary batch

The four control bits split the middle layer into two groups.
Each group is preserved by complementation. On one group we read
the weight of the remaining bits, on the other its complement.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.ManyCopies

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

abbrev Input (q : ℕ) := BitString (4+128*q)

variable {q : ℕ} {x y : Input q}

def flag (x : Input q) : BitString 4 := fun i => x (Fin.castAdd (128*q) i)
def dataBits (x : Input q) : BitString (128*q) := fun i => x (Fin.natAdd 4 i)
def size (x : Input q) := BitString.weight (flag x)
def count (x : Input q) := BitString.weight (dataBits x)

def branch (x : Input q) : Bool × ℕ :=
  if size x < 2 then (false,0) else if 2 < size x then (true,0) else
    if flag x 0 = flag x 1 then (false,count x) else (true,128*q-count x)

def side (x : Input q) := (branch x).1
def key (x : Input q) := (branch x).2
def index (x : Input q) := stage q (key x)

def target (q : ℕ) (x : Input q) :=
  if side x then !(pulse q (key x)) else pulse q (key x)

theorem flag_mono (q : ℕ) : Monotone (flag (q := q)) := fun _ _ h i => h (Fin.castAdd (128*q) i)

theorem count_mono (q : ℕ) : Monotone (count (q := q)) :=
  fun _ _ h => BitString.monotone_weight (fun i => h (Fin.natAdd 4 i))

theorem count_le (x : Input q) : count x ≤ 128*q := BitString.weight_le_length _

theorem size_le (x : Input q) : size x ≤ 4 := BitString.weight_le_length _

theorem size_mirror (x : Input q) : size (mirror x) = 4-size x := by
  simpa only [Fintype.card_fin] using! BitString.weight_not (flag x)

theorem count_mirror (x : Input q) : count (mirror x) = 128*q-count x := by
  simpa only [Fintype.card_fin] using! BitString.weight_not (dataBits x)

theorem index_le (x : Input q) : index x ≤ 32*q := min_le_right _ _

theorem branch_order (h : x ≤ y) :
    (side x = false ∧ side y = false ∧ key x ≤ key y) ∨
    (side x = true ∧ side y = true ∧ key y ≤ key x) ∨
    (side x = false ∧ side y = true ∧ (key x = 0 ∨ key y = 0)) := by
  have hs : size x ≤ size y := BitString.monotone_weight (flag_mono q h)
  by_cases hl : size x < 2
  · have he : branch x = (false,0) := by rw [branch,ite_eq_left hl]
    have hh : key x = 0 := congrArg Prod.snd he
    have ht : side x = false := congrArg Prod.fst he
    cases hy : side y <;> simp [ht,hh]
  by_cases hu : 2 < size y
  · have he : branch y = (true,0) := by
      rw [branch,ite_eq_right (by omega),ite_eq_left hu]
    have hh : key y = 0 := congrArg Prod.snd he
    have ht : side y = true := congrArg Prod.fst he
    cases hx : side x <;> simp [ht,hh]
  have he : flag x = flag y := BitString.eq_of_le_of_weight_eq (flag_mono q h)
    (show size x = size y by omega)
  simp only [side,key,branch,show size x = 2 by omega,show size y = 2 by omega,
    lt_self_iff_false,ite_false,he]
  split
  · exact Or.inl ⟨rfl,rfl,count_mono q h⟩
  exact Or.inr (Or.inl ⟨rfl,rfl,Nat.sub_le_sub_left (count_mono q h) _⟩)

theorem branch_pair (x : Input q) :
    (side x ≠ side (mirror x) ∧ key x = 0 ∧ key (mirror x) = 0) ∨
    (side x = side (mirror x) ∧ 128*q ≤ key x+key (mirror x)) := by
  have hs := size_le x
  have hw := count_le x
  have hf : flag (mirror x) 0 = flag (mirror x) 1 ↔ flag x 0 = flag x 1 := by
    change (!(flag x 0)) = (!(flag x 1)) ↔ _
    simp
  simp only [side,key,branch,size_mirror,count_mirror,hf]
  by_cases hl : size x < 2
  · simp [hl,show ¬ 4-size x < 2 by omega,show 2 < 4-size x by omega]
  by_cases hu : 2 < size x
  · simp [hl,hu,show 4-size x < 2 by omega]
  simp only [show size x = 2 by omega,show 4-2 = 2 by decide,lt_self_iff_false,ite_false]
  split <;> simp
  omega

theorem index_order (h : x ≤ y) :
    (side x = false ∧ side y = false ∧ index x ≤ index y) ∨
    (side x = true ∧ side y = true ∧ index y ≤ index x) ∨
    (side x = false ∧ side y = true ∧ (index x = 0 ∨ index y = 0)) := by
  rcases branch_order h with ⟨hx,hy,he⟩ | ⟨hx,hy,he⟩ | ⟨hx,hy,he⟩
  · exact Or.inl ⟨hx,hy,stage_mono q he⟩
  · exact Or.inr (Or.inl ⟨hx,hy,stage_mono q he⟩)
  refine Or.inr (Or.inr ⟨hx,hy,?_⟩)
  rcases he with he | he
  · exact Or.inl (by simp [index,stage,he])
  exact Or.inr (by simp [index,stage,he])

theorem target_mono (h : x ≤ y) (hs : side x = side y) (he : index x = index y) :
    target q x = true → target q y = true := by
  rcases branch_order h with ⟨hx,hy,hw⟩ | ⟨hx,hy,hw⟩ | ⟨hx,hy,_⟩
  · simpa [target,hx,hy] using pulse_mono hw he
  · simp only [target,hx,hy,ite_true,Bool.not_eq_true']
    exact fun hh => Bool.eq_false_iff.mpr fun ht =>
      Bool.false_ne_true (hh.symm.trans (pulse_mono hw (Eq.symm he) ht))
  simp [hx,hy] at hs

end QGCT.Gap.Slices.ManyCopies
