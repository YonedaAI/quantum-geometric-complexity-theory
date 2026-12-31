module

public import QGCT.Gap.FanPrice

/-!
# A self-dual output of fixed decrease on three bands

The first band contains inputs of weight at most two and the
last their complements. In the middle we use majority with ties
broken by the first input. The distinguished coordinates are the
first third of the inputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fan

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {m : ℕ}

abbrev Input (m : ℕ) := BitString (m+(m+m))
abbrev Wire (m : ℕ) := BooleanFunction (m+(m+m))

def front (x : Input m) : BitString m := fun i => x (Fin.castAdd (m+m) i)
def tail (x : Input m) : BitString (m+m) := fun i => x (Fin.natAdd m i)

def small (x : Input m) := BitString.weight x ≤ 2

def band (x : Input m) := if small x then 0 else if small (mirror x) then 2 else 1

def middle (hm : 3 ≤ m) (x : Input m) :=
  if BitString.weight x < BitString.weight (mirror x) then false else
  if BitString.weight (mirror x) < BitString.weight x then true else x ⟨0,by omega⟩

def extend (hm : 3 ≤ m) (f : Wire m) (x : Input m) :=
  if small x then f x else if small (mirror x) then !(f (mirror x)) else middle hm x

def rest (x : Input m) := decide (0 < BitString.weight (tail x))
def active (x : Input m) := decide (0 < BitString.weight x)

def side (hm : 3 ≤ m) := extend hm (fun _ => true)
def dataWire (hm : 3 ≤ m) := extend hm rest
def pivot (hm : 3 ≤ m) := extend hm active

def target (hm : 3 ≤ m) (x : Input m) :=
  med (side hm x) (dataWire hm x) (!(pivot hm x))

variable (hm : 3 ≤ m) {x y : Input m} {f : Wire m}

theorem weight_total (x : Input m) :
    BitString.weight x + BitString.weight (mirror x) = 3*m := by
  have hx := BitString.weight_le_length x
  have he : BitString.weight (mirror x) = m+(m+m)-BitString.weight x := by
    simpa only [Fintype.card_fin] using! BitString.weight_not x
  omega

theorem weight_split (x : Input m) :
    BitString.weight x = BitString.weight (front x) + BitString.weight (tail x) := by
  simp only [BitString.weight_eq_sum_toNat,front,tail,Fin.sum_univ_add]

theorem small_mono (h : x ≤ y) (hy : small y) : small x :=
  (BitString.monotone_weight h).trans hy

include hm in
theorem small_disjoint (hx : small x) : ¬ small (mirror x) := by
  have := weight_total x
  unfold small at *
  omega

theorem band_mono (m : ℕ) : Monotone (band (m := m)) := by
  intro x y h
  have hh := small_mono h
  have hl := small_mono (mirror_le h)
  unfold band
  split_ifs <;> first | omega | tauto

theorem middle_dual : SelfDual (middle hm) := by
  intro x
  simp only [middle,mirror_mirror,show mirror x ⟨0,by omega⟩ = !(x ⟨0,by omega⟩) by rfl]
  split_ifs <;> first | rfl | omega

theorem middle_mono : Monotone (middle hm) := by
  intro x y h
  have hh := BitString.monotone_weight h
  have hl := BitString.monotone_weight (mirror_le h)
  unfold middle
  split_ifs <;> first | exact h _ | omega | simp

theorem extend_dual (f : Wire m) : SelfDual (extend hm f) := by
  intro x
  by_cases hx : small x
  · simp [extend,hx,small_disjoint hm hx]
  by_cases hy : small (mirror x)
  · simp [extend,hx,hy]
  simp only [extend,mirror_mirror,hx,hy,ite_false]
  exact middle_dual hm x

theorem target_dual : SelfDual (target hm) := by
  intro x
  simp only [target,side,dataWire,pivot,extend_dual hm _ x,Bool.not_not]
  generalize extend hm (fun _ => true) x = a
  generalize extend hm rest x = b
  generalize extend hm active x = c
  cases a <;> cases b <;> cases c <;> decide

theorem extend_band (hf : Monotone f) (h : x ≤ y) (he : band x = band y) :
    extend hm f x ≤ extend hm f y := by
  have hh := hf h
  have hu := hf (mirror_le h)
  have hl := middle_mono hm h
  have hn : (!(f (mirror x))) ≤ !(f (mirror y)) := by
    cases hx : f (mirror x) <;> cases hy : f (mirror y) <;> simp [hx,hy] at hu ⊢
    exact hu
  unfold band at he
  unfold extend
  split_ifs at * <;> first | exact hh | exact hl | exact hn | omega

theorem rest_mono (m : ℕ) : Monotone (rest (m := m)) := by
  intro x y h
  have hh : tail x ≤ tail y := fun i => h (Fin.natAdd m i)
  simp only [rest,Bool.le_iff_imp,decide_eq_true_eq]
  exact fun hx => hx.trans_le (BitString.monotone_weight hh)

theorem active_mono (m : ℕ) : Monotone (active (m := m)) := by
  intro x y h
  simp only [active,Bool.le_iff_imp,decide_eq_true_eq]
  exact fun hx => hx.trans_le (BitString.monotone_weight h)

theorem target_low (hx : small x) :
    target hm x = (rest x || !active x) := by
  simp [target,side,dataWire,pivot,extend,hx,med]
  cases rest x <;> cases active x <;> decide

theorem target_mid (hx : ¬ small x) (hy : ¬ small (mirror x)) :
    target hm x = middle hm x := by
  simp only [target,side,dataWire,pivot,extend,hx,hy,ite_false]
  cases middle hm x <;> decide

end QGCT.Gap.Slices.Fan
