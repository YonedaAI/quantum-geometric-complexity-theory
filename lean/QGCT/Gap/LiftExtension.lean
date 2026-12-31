module

public import QGCT.Gap.LiftScore

/-!
# A monotone self-dual word containing any Boolean function

At exact weighted balance, the last control selects between g and
its dual. Two guards allow the value there to be forced either way.
Both off-slice values are fixed by the weighted majority test.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {k r : ℕ} {z : Room k r}

def feed (z : Room k r) : BitString k :=
  fun i => data z i ^^ (!(flags z 2))

def tie (g : BooleanFunction k) (z : Room k r) : Bool :=
  med (flags z 0) (flags z 1) (g (feed z) ^^ (!(flags z 2)))

def embed (r : ℕ) (g : BooleanFunction k) : BooleanFunction (k+(r+3)) :=
  fun z => decide (halfway r + 1 ≤ score z) || (decide (halfway r ≤ score z) && tie g z)

theorem feed_mirror (z : Room k r) : feed (mirror z) = feed z := by
  funext i
  change ((!(data z i)) ^^ (!(!(flags z 2)))) = _
  rw [feed]
  cases data z i <;> cases flags z 2 <;> rfl

theorem tie_mirror (g : BooleanFunction k) (z : Room k r) :
    tie g (mirror z) = !(tie g z) := by
  rw [tie,feed_mirror,tie,show flags (mirror z) = mirror (flags z) by rfl]
  unfold mirror
  cases flags z 0 <;> cases flags z 1 <;> cases flags z 2 <;> cases g (feed z) <;> rfl

theorem low (g : BooleanFunction k) (h : score z < halfway r) : embed r g z = false := by
  simp [embed,not_le_of_gt h,show ¬ halfway r + 1 ≤ score z by omega]

theorem high (g : BooleanFunction k) (h : halfway r < score z) : embed r g z = true := by
  simp [embed,show halfway r + 1 ≤ score z by omega]

theorem center (g : BooleanFunction k) (h : score z = halfway r) : embed r g z = tie g z := by
  simp [embed,h]

theorem mono (hr : k+4 ≤ 2^r) (g : BooleanFunction k) : Monotone (embed r g) := by
  intro x y h
  rcases h.eq_or_lt with rfl | h'
  · exact le_rfl
  have hs := score_strict hr h'
  by_cases he : score x < halfway r
  · rw [low g he]; simp
  rw [high g (by omega : halfway r < score y)]
  simp

theorem dual (hr : k+4 ≤ 2^r) (g : BooleanFunction k) : SelfDual (embed r g) := by
  intro z
  have he := score_pair hr z
  rcases lt_trichotomy (score z) (halfway r) with h | h | h
  · rw [high g (by omega : halfway r < score (mirror z)),low g h]; rfl
  · rw [center g (by omega : score (mirror z) = halfway r),center g h,tie_mirror]
  rw [low g (by omega : score (mirror z) < halfway r),high g h]; rfl

theorem packed_score (hr : k+4 ≤ 2^r) (x : BitString k) (y : BitString r) (a b : Bool) :
    score (pack x y a b true) = halfway r ↔
      BitString.weight x + value r y + a.toNat + b.toNat = k+2 := by
  have he := balance hr
  simp [score]
  omega

theorem embedded (hr : k+4 ≤ 2^r) (g : BooleanFunction k) (x : BitString k) (y : BitString r)
    (h : BitString.weight x + value r y = k+1) : embed r g (pack x y true false true) = g x := by
  rw [center g ((packed_score hr x y true false).mpr (by simp; omega))]
  have hf : feed (pack x y true false true) = x := funext fun i => by simp [feed]
  simp [tie,med,hf]


end QGCT.Gap.Slices.Lift
