module

public import QGCT.Gap.GatherRepair

/-!
# Full chains for both choices of extension bit

Each middle branch supplies exactly 32q specified drops. Along a
single chain of either self-dual extension we see both halves.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.ManyCopies

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {q k i j : ℕ}

def sample (q : ℕ) (a : Bool) (j : ℕ) : Input q := Fin.append (TwoCopy.marks a) (prefixOnes (128*q) j)

theorem sample_mono (q : ℕ) (a : Bool) (h : i ≤ j) : sample q a i ≤ sample q a j := by
  intro k
  change Fin (4+(128*q)) at k
  cases k using Fin.addCases with
  | left k => simp only [sample,Fin.append_left,le_refl]
  | right k =>
    simp only [sample,Fin.append_right,prefixOnes,Bool.le_iff_imp,decide_eq_true_eq]
    omega

theorem sample_flag (q : ℕ) (a : Bool) (j : ℕ) : flag (sample q a j) = TwoCopy.marks a :=
  funext fun i => Fin.append_left _ _ i

theorem sample_size (q : ℕ) (a : Bool) (j : ℕ) : size (sample q a j) = 2 := by
  rw [size,sample_flag]
  cases a <;> decide

theorem sample_count (a : Bool) (hj : j ≤ (128*q)) : count (sample q a j) = j := by
  rw [count,show dataBits (sample q a j) = prefixOnes (128*q) j from funext fun i => Fin.append_right _ _ i]
  exact prefix_weight hj

theorem middle_value (x : Input q) (h : size x = 2) :
    target q x = if flag x 0 = flag x 1 then pulse q (count x) else !(pulse q ((128*q)-count x)) := by
  simp only [target,side,key,branch,h,lt_self_iff_false,ite_false]
  split <;> rfl

theorem sample_value (a : Bool) (hj : j ≤ (128*q)) :
    target q (sample q a j) = if a then !(pulse q ((128*q)-j)) else pulse q j := by
  rw [middle_value _ (sample_size _ _ _),sample_flag,sample_count a hj]
  cases a <;> rfl

theorem mirror_value (a : Bool) (hj : j ≤ (128*q)) :
    target q (mirror (sample q a j)) = if a then !(pulse q j) else pulse q ((128*q)-j) := by
  have he : size (mirror (sample q a j)) = 2 := by rw [size_mirror,sample_size]
  have hf : flag (mirror (sample q a j)) = mirror (TwoCopy.marks a) := congrArg mirror (sample_flag _ _ _)
  rw [middle_value _ he,hf,count_mirror,sample_count a hj,Nat.sub_sub_self hj]
  cases a <;> rfl

theorem target_nondual : ¬ SelfDual (target q) := by
  intro h
  have hh := h (sample q false 0)
  rw [mirror_value false (Nat.zero_le (128*q)),sample_value false (Nat.zero_le (128*q))] at hh
  simp [pulse] at hh
  omega

def point (q : ℕ) (a e : Bool) (j : ℕ) := withBit e (sample q a j)

theorem point_le (q : ℕ) (a : Bool) {b c : Bool} (he : b ≤ c) (h : i ≤ j) :
    point q a b i ≤ point q a c j := by
  intro k
  induction k using Fin.cases with
  | zero => exact he
  | succ k => simpa [point,withBit] using sample_mono q a h k

theorem point_value (a e : Bool) (hj : j ≤ (128*q)) :
    dualWire a (target q) (point q a e j) = if e then !(pulse q ((128*q)-j)) else pulse q j := by
  have ht : lowerBits (point q a e j) = sample q a j := by
    funext k
    simp [lowerBits,point,withBit]
  rw [dualWire,ht,show point q a e j 0 = e by rfl,sample_value a hj,mirror_value a hj]
  cases a <;> cases e <;> simp

def start (q : ℕ) (i : ℕ) := if i < 32*q then 2*i+1 else 2*i

def before (q : ℕ) (a : Bool) (i : ℕ) := point q a (decide (32*q ≤ i)) (start q i)
def after (q : ℕ) (a : Bool) (i : ℕ) := point q a (decide (32*q ≤ i)) (start q i+1)

theorem before_le_after (q : ℕ) (a : Bool) (i : ℕ) : before q a i ≤ after q a i :=
  point_le _ _ le_rfl (Nat.le_succ _)

theorem after_le_before (q : ℕ) (a : Bool) (i : ℕ) : after q a i ≤ before q a (i+1) := by
  apply point_le
  · simp only [Bool.le_iff_imp,decide_eq_true_eq]
    omega
  unfold start
  split_ifs <;> omega

theorem drop (a : Bool) (hi : i < 64*q) :
    dualWire a (target q) (before q a i) = true ∧ dualWire a (target q) (after q a i) = false := by
  have hu : start q i+1 ≤ (128*q) := by unfold start; split <;> omega
  rw [before,after,point_value a _ (show start q i ≤ (128*q) by omega),point_value a _ hu]
  by_cases h : i < 32*q
  · simp only [start,h,ite_true,show ¬ 32*q ≤ i by omega,decide_false,Bool.false_eq_true,ite_false,
      pulse,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  simp only [start,h,ite_false,show 32*q ≤ i by omega,decide_true,ite_true,pulse,
    Bool.not_eq_true',Bool.not_eq_false',decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem rank_before (a : Bool) (i : ℕ) (hi : i ≤ 64*q) :
    i ≤ decreaseTo (panel {dualWire a (target q)}) (before q a i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hr := isDescentRank_decreaseTo (panel {dualWire a (target q)})
    have h₁ := before_le_after q a i
    have he : decreaseTo (panel {dualWire a (target q)}) (before q a i) <
        decreaseTo (panel {dualWire a (target q)}) (after q a i) := by
      apply (hr.monotone h₁).lt_of_ne
      intro h
      have hu := panel_le.mp (hr.preserves_eq h₁ h) _ (Set.mem_singleton (dualWire a (target q)))
      obtain ⟨hx,hy⟩ := drop a (i := i) hi
      exact Bool.false_ne_true (hy.symm.trans (hu hx))
    exact (Nat.succ_le_of_lt ((ih (by omega)).trans_lt he)).trans (hr.monotone (after_le_before q a i))

theorem extension_lower (hk : 32*q = 2^k) (a : Bool) : k+2 ≤ inversions {dualWire a (target q)} := by
  have hs : 64*q ≤ decrease (panel {dualWire a (target q)}) :=
    (rank_before a (64*q) le_rfl).trans (decreaseTo_le_decrease _ _)
  by_contra! hh
  have hl : Nat.clog 2 (decrease (panel {dualWire a (target q)})+1) ≤ k+1 := by
    unfold inversions at hh
    omega
  rw [Nat.clog_le_iff_le_pow (by decide),pow_succ,← hk] at hl
  omega

theorem one_lower (hk : 32*q = 2^k) : k+3 ≤ profileCost 2 {target q} := by
  rw [two_row_single,ite_eq_right target_nondual]
  have hl := le_min (extension_lower hk false) (extension_lower hk true)
  omega

end QGCT.Gap.Slices.ManyCopies
