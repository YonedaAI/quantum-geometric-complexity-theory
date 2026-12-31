module

public import QGCT.Gap.TwoCopyExample

/-!
# Two 32-drop paths through the self-dual extensions

The controls 1100 and 1010 isolate the two middle branches. On
each path the first half has sixteen downward jumps before the
control bit changes and the second half has sixteen after it.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.TwoCopy

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {i j : ℕ}

def marks (a : Bool) : BitString 4 := ![true,!a,a,false]

def sample (a : Bool) (j : ℕ) : Input := Fin.append (marks a) (prefixOnes 64 j)

theorem sample_mono (a : Bool) (h : i ≤ j) : sample a i ≤ sample a j := by
  intro k
  change Fin (4+64) at k
  cases k using Fin.addCases with
  | left k => simp only [sample,Fin.append_left,le_refl]
  | right k =>
    simp only [sample,Fin.append_right,prefixOnes,Bool.le_iff_imp,decide_eq_true_eq]
    omega

theorem sample_flag (a : Bool) (j : ℕ) : flag (sample a j) = marks a :=
  funext fun i => Fin.append_left _ _ i

theorem sample_size (a : Bool) (j : ℕ) : size (sample a j) = 2 := by
  rw [size,sample_flag]
  cases a <;> decide

theorem sample_count (a : Bool) (hj : j ≤ 64) : count (sample a j) = j := by
  rw [count,show dataBits (sample a j) = prefixOnes 64 j from funext fun i => Fin.append_right _ _ i]
  exact prefix_weight hj

theorem middle_value (x : Input) (h : size x = 2) :
    target x = if flag x 0 = flag x 1 then pulse (count x) else !(pulse (64-count x)) := by
  simp only [target,state,h,lt_self_iff_false,ite_false]
  split <;> rfl

theorem sample_value (a : Bool) (hj : j ≤ 64) :
    target (sample a j) = if a then !(pulse (64-j)) else pulse j := by
  rw [middle_value _ (sample_size _ _),sample_flag,sample_count a hj]
  cases a <;> rfl

theorem mirror_value (a : Bool) (hj : j ≤ 64) :
    target (mirror (sample a j)) = if a then !(pulse j) else pulse (64-j) := by
  have he : size (mirror (sample a j)) = 2 := by rw [size_mirror,sample_size]
  have hf : flag (mirror (sample a j)) = mirror (marks a) := congrArg mirror (sample_flag _ _)
  rw [middle_value _ he,hf,count_mirror,sample_count a hj,Nat.sub_sub_self hj]
  cases a <;> rfl

theorem target_nondual : ¬ SelfDual target := by
  intro h
  have hh := h (sample false 0)
  rw [mirror_value false (by decide : 0 ≤ 64),sample_value false (by decide : 0 ≤ 64)] at hh
  contradiction

def point (a e : Bool) (j : ℕ) := withBit e (sample a j)

theorem point_le (a : Bool) {b c : Bool} (he : b ≤ c) (h : i ≤ j) :
    point a b i ≤ point a c j := by
  intro k
  induction k using Fin.cases with
  | zero => exact he
  | succ k => simpa [point,withBit] using sample_mono a h k

theorem point_value (a e : Bool) (hj : j ≤ 64) :
    dualWire a target (point a e j) = if e then !(pulse (64-j)) else pulse j := by
  have ht : lowerBits (point a e j) = sample a j := by
    funext k
    simp [lowerBits,point,withBit]
  rw [dualWire,ht,show point a e j 0 = e by rfl,sample_value a hj,mirror_value a hj]
  cases a <;> cases e <;> simp

def start (i : ℕ) := if i < 16 then 2*i+1 else 2*i

def before (a : Bool) (i : ℕ) := point a (decide (16 ≤ i)) (start i)
def after (a : Bool) (i : ℕ) := point a (decide (16 ≤ i)) (start i+1)

theorem before_le_after (a : Bool) (i : ℕ) : before a i ≤ after a i :=
  point_le _ le_rfl (Nat.le_succ _)

theorem after_le_before (a : Bool) (i : ℕ) : after a i ≤ before a (i+1) := by
  apply point_le
  · simp only [Bool.le_iff_imp,decide_eq_true_eq]
    omega
  unfold start
  split_ifs <;> omega

theorem drop (a : Bool) (hi : i < 32) :
    dualWire a target (before a i) = true ∧ dualWire a target (after a i) = false := by
  have hu : start i+1 ≤ 64 := by unfold start; split <;> omega
  rw [before,after,point_value a _ (show start i ≤ 64 by omega),point_value a _ hu]
  by_cases h : i < 16
  · simp only [start,h,ite_true,show ¬ 16 ≤ i by omega,decide_false,Bool.false_eq_true,ite_false,
      pulse,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  simp only [start,h,ite_false,show 16 ≤ i by omega,decide_true,ite_true,pulse,
    Bool.not_eq_true',Bool.not_eq_false',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

end QGCT.Gap.Slices.TwoCopy
