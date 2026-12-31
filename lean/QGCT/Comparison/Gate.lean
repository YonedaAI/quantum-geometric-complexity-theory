module

public import QGCT.Uniform.Selector
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Universally checkable comparison records

Use the word space itself, with its ordinary binary encoding. Each
nonempty address has one leading port bit and four fields x, y, k, t.
The depth and time budget are unary. All words admit a parsing. Tests
are polynomial in the full address length, which may be far larger
than the length of either word compared.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

namespace QGCT.Comparison

def left (w : Word) := undelimit w
def right (w : Word) := undelimit (dropDelimited w)
def depth (w : Word) := (undelimit (dropDelimited (dropDelimited w))).length
def time (w : Word) := (dropDelimited (dropDelimited (dropDelimited w))).length

def encode (x y : Word) (k t : ℕ) :=
  delimit x ++ (delimit y ++ (delimit (encUnary k) ++ encUnary t))

@[simp] theorem left_code (x y : Word) (k t : ℕ) : left (encode x y k t) = x := by
  simp [left,encode,undelimit_delimit_append]

@[simp] theorem right_code (x y : Word) (k t : ℕ) : right (encode x y k t) = y := by
  simp [right,encode,dropDelimited_delimit_append,undelimit_delimit_append]

@[simp] theorem depth_code (x y : Word) (k t : ℕ) : depth (encode x y k t) = k := by
  simp [depth,encode,dropDelimited_delimit_append,undelimit_delimit_append]

@[simp] theorem time_code (x y : Word) (k t : ℕ) : time (encode x y k t) = t := by
  simp [time,encode,dropDelimited_delimit_append]

/-- With sector mode on, the two source words must have equal lengths.
The full addresses preserved by the flip have equal lengths in either mode. -/
def Compatible (s : Bool) (k : ℕ) (x y : Word) :=
  (s = true → x.length = y.length) ∧ k ≤ x.length ∧ k ≤ y.length ∧
    Same requirement k x y

def within (x : Word) (i t : ℕ) := decide (capPow (2*x.length+2) i (t+1) ≤ t)

def legal (s : Bool) (x y : Word) (k t : ℕ) : Bool :=
  (!s || decide (x.length = y.length)) && decide (k ≤ x.length) && decide (k ≤ y.length) &&
  (List.range k).all fun i =>
    within x i t && within y i t && decide (memReq i t x = memReq i t y)

def score (s : Bool) (w : Word) : ℕ :=
  if legal s (left w) (right w) (depth w) (time w) then depth w else 0

@[fun_prop] theorem legal_poly {α : Type} {enc : α ↪ Word}
    {x y : α → Word} {k t : α → ℕ} (s : Bool)
    (hx : ComputableInPolyTime x enc encBits) (hy : ComputableInPolyTime y enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => legal s (x a) (y a) (k a) (t a)) enc encBool := by
  unfold legal within
  fun_prop

set_option maxHeartbeats 800000 in
theorem score_poly (s : Bool) : ComputableInPolyTime (score s) encBits encUnary := by
  polytime [score,left,right,depth,time]

def src (w : Word) := if w.getD 0 false then right w.tail else left w.tail
def strength (s : Bool) (w : Word) := score s w.tail

theorem src_poly : ComputableInPolyTime src encBits encBits := by
  polytime [src,left,right]

theorem strength_poly (s : Bool) : ComputableInPolyTime (strength s) encBits encUnary :=
  (score_poly s).comp (by fun_prop)

theorem within_iff (x : Word) (i t : ℕ) : within x i t = true ↔ clock i x.length ≤ t := by
  simp [within,capPow,min_le_iff,clock]

theorem legal_iff (s : Bool) (x y : Word) (k t : ℕ) :
    legal s x y k t = true ↔ Compatible s k x y ∧
      (∀ i < k, clock i x.length ≤ t ∧ clock i y.length ≤ t) := by
  have h : (!s || decide (x.length = y.length)) = true ↔ (s = true → x.length = y.length) := by
    cases s <;> simp
  simp only [legal,Bool.and_eq_true,h,decide_eq_true_eq,List.all_eq_true,List.mem_range,within_iff]
  constructor
  · rintro ⟨⟨⟨hl,hk⟩,hj⟩,ha⟩
    refine ⟨⟨hl,hk,hj,fun i hi => ?_⟩,fun i hi => (ha i hi).1⟩
    obtain ⟨⟨hc,hd⟩,he⟩ := ha i hi
    rw [Bool.eq_iff_iff,memReq_iff,memReq_iff,and_iff_right hc,and_iff_right hd] at he
    exact he
  rintro ⟨⟨hl,hk,hj,he⟩,hc⟩
  refine ⟨⟨⟨hl,hk⟩,hj⟩,fun i hi => ⟨hc i hi,?_⟩⟩
  rw [Bool.eq_iff_iff,memReq_iff,memReq_iff,and_iff_right (hc i hi).1,
    and_iff_right (hc i hi).2,he i hi]

variable {s : Bool} {x y : Word} {k : ℕ}

theorem accepted {w : Word} (h : 0 < score s w) :
    Compatible s (score s w) (left w) (right w) := by
  unfold score at *
  split at h
  next he =>
    rw [ite_eq_left he]
    exact ((legal_iff _ _ _ _ _).mp he).1
  omega

theorem Compatible.complete (ha : Compatible s k x y) :
    ∀ᶠ t in atTop, score s (encode x y k t) = k := by
  have h (i : ℕ) (_ : i ∈ Set.Iio k) :
      ∀ᶠ t in atTop, clock i x.length ≤ t ∧ clock i y.length ≤ t :=
    (eventually_ge_atTop _).and (eventually_ge_atTop _)
  filter_upwards [(eventually_all_finite (Set.finite_Iio k)).mpr h] with t ht
  have he := (legal_iff s x y k t).mpr ⟨ha,ht⟩
  simp only [score,left_code,right_code,depth_code,time_code,he,ite_true]

theorem Compatible.down (ha : Compatible s k x y) {i : ℕ} (hi : i ≤ k) :
    Compatible s i x y :=
  ⟨ha.1,hi.trans ha.2.1,hi.trans ha.2.2.1,fun _ hj => ha.2.2.2 _ (lt_of_lt_of_le hj hi)⟩

end QGCT.Comparison
