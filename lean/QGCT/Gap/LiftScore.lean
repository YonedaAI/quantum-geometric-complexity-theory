module

public import QGCT.Gap.LiftPopcount

/-!
# Positive weights on three blocks of coordinates

The first block is an ordinary word. A binary number in the second
block will put that word on the middle slice. Three more controls
allow unrestricted Boolean computations on the slice, enforcing
self-duality and essentiality even for a constant function.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

abbrev Room (k r : ℕ) := BitString (k + (r + 3))

variable {k r : ℕ}

def pack (x : BitString k) (y : BitString r) (a b t : Bool) : Room k r :=
  Fin.append x (Fin.append y ![a,b,t])

def data (z : Room k r) : BitString k := fun i => z (i.castAdd (r+3))

def extra (z : Room k r) : BitString r := fun i => z (Fin.natAdd k (i.castAdd 3))

def flags (z : Room k r) : BitString 3 := fun i => z (Fin.natAdd k (Fin.natAdd r i))

@[simp] theorem data_pack (x : BitString k) (y : BitString r) (a b t : Bool) :
    data (pack x y a b t) = x := funext fun _ => by simp [data,pack]

@[simp] theorem extra_pack (x : BitString k) (y : BitString r) (a b t : Bool) :
    extra (pack x y a b t) = y := funext fun _ => by simp [extra,pack]

@[simp] theorem flags_pack (x : BitString k) (y : BitString r) (a b t : Bool) :
    flags (pack x y a b t) = ![a,b,t] := funext fun _ => by simp [flags,pack]

theorem room_ext {x y : Room k r} (hd : data x = data y) (he : extra x = extra y)
    (hf : flags x = flags y) : x = y := by
  funext i
  induction i using Fin.addCases with
  | left i => exact congrFun hd i
  | right i =>
    induction i using Fin.addCases with
    | left j => exact congrFun he j
    | right j => exact congrFun hf j

def halfway (r : ℕ) := 2^r - 1

def load (k r : ℕ) := halfway r - (k+2)

def score (z : Room k r) :=
  BitString.weight (data z) + value r (extra z) + (flags z 0).toNat +
    (flags z 1).toNat + load k r * (flags z 2).toNat

theorem balance (hr : k+4 ≤ 2^r) : load k r + k + 2 = halfway r := by
  unfold load halfway
  omega

theorem weight_pair (x : BitString k) :
    BitString.weight x + BitString.weight (mirror x) = k := by
  have h : BitString.weight (mirror x) = k - BitString.weight x := by
    simpa only [Fintype.card_fin] using! BitString.weight_not x
  rw [h,Nat.add_sub_of_le (BitString.weight_le_length x)]

theorem score_pair (hr : k+4 ≤ 2^r) (x : Room k r) :
    score x + score (mirror x) = 2*halfway r := by
  have h₀ := balance hr
  have h₁ := weight_pair (data x)
  have h₂ : value r (extra x) + value r (mirror (extra x)) = halfway r := by
    have h := value_complement (extra x)
    unfold halfway
    omega
  rw [score,score,show data (mirror x) = mirror (data x) by rfl,
    show extra (mirror x) = mirror (extra x) by rfl,show flags (mirror x) = mirror (flags x) by rfl]
  unfold mirror
  unfold mirror at h₁ h₂
  cases flags x 0 <;> cases flags x 1 <;> cases flags x 2 <;>
    simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false,mul_zero,mul_one] <;>
    omega

theorem bool_inj : Function.Injective Bool.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all

theorem score_strict (hr : k+4 ≤ 2^r) : StrictMono (score (k := k) (r := r)) := by
  intro x y h
  have hd : data x ≤ data y := fun i => h.le (i.castAdd _)
  have he : extra x ≤ extra y := fun i => h.le (Fin.natAdd _ (i.castAdd _))
  have hf : flags x ≤ flags y := fun i => h.le (Fin.natAdd _ (Fin.natAdd _ i))
  have hw := BitString.monotone_weight hd
  have hv := value_mono r he
  have h₀ := Bool.toNat_le_toNat (hf 0)
  have h₁ := Bool.toNat_le_toNat (hf 1)
  have h₂ := Nat.mul_le_mul_left (load k r) (Bool.toNat_le_toNat (hf 2))
  have hp : 0 < load k r := by unfold load halfway; omega
  unfold score
  by_contra! h'
  apply h.ne
  refine room_ext (BitString.eq_of_le_of_weight_eq hd (by omega)) (value_inj r (by omega)) ?_
  funext i
  fin_cases i
  · exact bool_inj (show (flags x 0).toNat = (flags y 0).toNat by omega)
  · exact bool_inj (show (flags x 1).toNat = (flags y 1).toNat by omega)
  exact bool_inj (Nat.eq_of_mul_eq_mul_left hp
    (show load k r * (flags x 2).toNat = load k r * (flags y 2).toNat by omega))


end QGCT.Gap.Slices.Lift
