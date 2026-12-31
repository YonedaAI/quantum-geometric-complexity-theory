module

public import QGCT.Cycles.Advance

/-!
# Two laps and a splice at one undistinguished vertex
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

variable {α I J L : Type*} {p t : ℕ}

namespace Laps

variable [NeZero t]

/-- The second coordinate indicates the lap. -/
def roll (x : Fin t × Bool) : Fin t × Bool :=
  if h : x.1.val+1<t then (⟨x.1.val+1,h⟩,x.2) else (0,!x.2)

def splice (a : Fin t) (x : Fin t × Bool) : Fin t × Bool :=
  if (roll x).1=a then (a,!(roll x).2) else roll x

def place (x : Fin t × Bool) : ℕ := if x.2 then t+x.1.val else x.1.val

/-- The lap count after changing the origin to the splice. -/
def side (a : Fin t) (x : Fin t × Bool) : Bool :=
  if x.1.val<a.val then !x.2 else x.2

omit [NeZero t] in
theorem place_lt (x : Fin t × Bool) : place x < 2*t := by
  unfold place
  split <;> omega

omit [NeZero t] in
theorem place_injective : Function.Injective (place (t:=t)) := by
  rintro ⟨i,_ | _⟩ ⟨j,_ | _⟩ h <;> simp [place] at h ⊢ <;> omega

theorem roll_place (x : Fin t × Bool) : place (roll x)=(place x+1)%(2*t) := by
  rcases x with ⟨i,_ | _⟩
  · rw [Nat.mod_eq_of_lt (by simp [place];omega : place (i,false)+1<2*t)]
    by_cases h : i.val+1<t
    · simp [roll,h,place]
    simp [roll,h,place];omega
  by_cases h : i.val+1<t
  · rw [Nat.mod_eq_of_lt (by simp [place];omega : place (i,true)+1<2*t)]
    simp [roll,h,place,Nat.add_assoc]
  rw [show place (i,true)+1=2*t by simp [place];omega,Nat.mod_self]
  simp [roll,h,place]

theorem splice_first (a : Fin t) (x : Fin t × Bool) : (splice a x).1=(roll x).1 := by
  unfold splice
  split
  · exact (by assumption : (roll x).1=a).symm
  rfl

theorem splice_place (a : Fin t) (x : Fin t × Bool) :
    (splice a x).1.val=(x.1.val+1)%t := by
  rw [splice_first]
  by_cases h : x.1.val+1<t
  · simp [roll,h,Nat.mod_eq_of_lt h]
  rw [show x.1.val+1=t by omega,Nat.mod_self]
  simp [roll,h]

theorem splice_side (a : Fin t) (x : Fin t × Bool) : side a (splice a x) = side a x := by
  rcases x with ⟨i,b⟩
  by_cases h : i.val+1<t
  · simp only [splice,roll,h,dite_true,side,Fin.ext_iff]
    split_ifs <;> simp_all only [Bool.not_not] <;> omega
  simp only [splice,roll,h,dite_false,side,Fin.ext_iff,Fin.val_zero]
  split_ifs <;> simp_all only [Bool.not_not,Fin.val_zero] <;> omega

omit [NeZero t] in
theorem splice_injective (a : Fin t) (x y : Fin t × Bool)
    (hf : x.1.val=y.1.val) (hs : side a x=side a y) : x=y := by
  apply Prod.ext (Fin.ext hf)
  unfold side at hs
  rw [hf] at hs
  split at hs <;> simpa using hs

end Laps


end QGCT.Cycles
