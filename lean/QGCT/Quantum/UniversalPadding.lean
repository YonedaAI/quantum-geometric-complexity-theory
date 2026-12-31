module

public import QGCT.Quantum.UniversalOverlap

/-!
# Distance on all raw words by padding to a dyadic input count
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {n m k l d s : ℕ}
    {p : Program signature n k} {q : Program signature n l}
    {r : Program signature n m}
    {X Y Z : Type}

variable {F : X → Signal n} {G : Y → Signal n} {H : Z → Signal n}
    {a b : Signal n} {x y : BitString n}

def level (n : ℕ) := Nat.log 2 n + 1
def padded (n : ℕ) := 2^level n

lemma padded_lt (n : ℕ) : n < padded n := Nat.lt_pow_succ_log_self (by decide) _

lemma padded_le (hn : 0 < n) : padded n ≤ 2*n := by
  rw [padded,level,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')

def originals (n : ℕ) [NeZero n] (i : Fin (padded n)) : Signal n :=
  fun x => x (Fin.ofNat n i.val)

variable [NeZero n]

lemma available_raw (p : Program signature n k) : Produces p (originals n) :=
  fun i => ⟨.input (Fin.ofNat n i.val),fun _ => rfl⟩

lemma originals_change (h : x ≠ y) : 0 < (diff (originals n) x y).card := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let j : Fin (padded n) := ⟨i.val,i.isLt.trans (padded_lt _)⟩
  have he : Fin.ofNat n j.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by unfold originals;rw [he];exact hi⟩⟩

abbrev Space (n : ℕ) := Width (Fin (padded n))

lemma space (n : ℕ) : Fintype.card (Space n) = 4*padded n := by
  simp [Space,Width]

lemma density {G : Space n → Signal n} (hd : Distance (originals n) G) (h : x ≠ y) :
    Fintype.card (Space n) ≤ 8000*(diff G x y).card := by
  have he := hd x y (originals_change h)
  have he' := (Fintype.card_fin (padded n)).ge.trans he
  rw [space]
  omega


end QGCT.Quantum.Universal
