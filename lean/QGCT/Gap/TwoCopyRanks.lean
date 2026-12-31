module

public import QGCT.Gap.TwoRanks

/-!
# A short rank schedule for two copies

There are sixteen drops along each branch. The left and right
ranks advance together every third drop. This resets the auxiliary
rank, which otherwise increases across any unresolved comparison.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.TwoCopy

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

structure State where
  u : ℕ
  v : ℕ
  z : ℕ
  bit : Bool

def reverseState (x : State) : State := ⟨15-x.v,15-x.u,3-x.z,!x.bit⟩

structure Ordered (x y : State) : Prop where
  left : x.u ≤ y.u
  right : x.v ≤ y.v
  both : x.u = y.u → x.v = y.v → x.bit = true → y.bit = true
  ordered : x.u = y.u ∨ x.v = y.v → x.z ≤ y.z
  same : x.u = y.u ∨ x.v = y.v → x.z = y.z → x.bit = true → y.bit = true

def Bounded (x : State) := x.u ≤ 15 ∧ x.v ≤ 15 ∧ x.z ≤ 3

variable {x y : State} {j k w t : ℕ}

theorem Ordered.reverse (h : Ordered x y) (hx : Bounded x) (hy : Bounded y) :
    Ordered (reverseState y) (reverseState x) := by
  obtain ⟨u,v,g,m,e⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := hx
  obtain ⟨h₄,h₅,h₆⟩ := hy
  constructor <;> simp only [reverseState,Bool.not_eq_true']
  · omega
  · omega
  · intro a b c
    exact Bool.eq_false_iff.mpr fun d => Bool.false_ne_true
      (c.symm.trans (g (by omega) (by omega) d))
  · intro a
    have := m (by omega)
    omega
  intro a b c
  exact Bool.eq_false_iff.mpr fun d => Bool.false_ne_true
    (c.symm.trans (e (by omega) (by omega) d))

def stage (w : ℕ) := min (w/2) 16

def offset (j : ℕ) := if j < 2 then 0 else if j < 16 then 1 else 2

def left (j : ℕ) := j/3 + offset j

def right (j : ℕ) := j+1 - offset j

def pulse (w : ℕ) := decide (w < 32 ∧ w%2 = 1)

def low (w : ℕ) : State :=
  ⟨left (stage w),right (stage w),stage w % 3,pulse w⟩

def high (w : ℕ) : State := reverseState (low w)

def bottom := low 0
def top := high 0

theorem ranks_bound (hj : j ≤ 16) : left j ≤ 7 ∧ 1 ≤ right j ∧ right j ≤ 15 := by
  unfold left right offset
  split_ifs <;> omega

theorem ranks_step (hj : j ≤ k) (hk : k ≤ 16) :
    left j ≤ left k ∧ right j ≤ right k ∧
    (left j = left k ∨ right j = right k → j/3 = k/3) ∧
    (left j = left k → right j = right k → j = k) := by
  unfold left right offset
  split_ifs <;> omega

theorem low_bound (w : ℕ) : Bounded (low w) := by
  obtain ⟨h₁,_,h₂⟩ := ranks_bound (min_le_right (w/2) 16)
  exact ⟨h₁.trans (by decide),h₂,(Nat.mod_lt _ (by decide : 0 < 3)).le⟩

theorem high_bound (w : ℕ) : Bounded (high w) :=
  ⟨Nat.sub_le _ _,Nat.sub_le _ _,Nat.sub_le _ _⟩

theorem pulse_mono (h : w ≤ t) (he : stage w = stage t) : pulse w = true → pulse t = true := by
  unfold stage at he
  simp only [pulse,decide_eq_true_eq]
  omega

theorem low_order (h : w ≤ t) : Ordered (low w) (low t) := by
  have hl : stage w ≤ stage t := min_le_min_right _ (Nat.div_le_div_right h)
  obtain ⟨h₁,h₂,hd,he⟩ := ranks_step hl (min_le_right _ 16)
  refine ⟨h₁,h₂,fun a b => pulse_mono h (he a b),?_,?_⟩
  · intro hs
    have := hd hs
    change stage w % 3 ≤ stage t % 3
    omega
  intro hs hc
  have := hd hs
  change stage w % 3 = stage t % 3 at hc
  exact pulse_mono h (by omega)

theorem high_order (h : w ≤ t) : Ordered (high t) (high w) :=
  (low_order h).reverse (low_bound w) (low_bound t)

theorem low_top (w : ℕ) : Ordered (low w) top := by
  obtain ⟨hu,hv,hz⟩ := low_bound w
  have hl : (low w).u ≤ 7 := (ranks_bound (min_le_right (w/2) 16)).1
  exact ⟨hl.trans (show 7 ≤ 14 by decide),hv,fun _ _ _ => rfl,fun _ => hz,fun _ _ _ => rfl⟩

theorem bottom_high (w : ℕ) : Ordered bottom (high w) :=
  (low_top w).reverse (low_bound w) (high_bound 0)

theorem low_pair (h : 64 ≤ w+t) :
    (low w).u + (low t).u < 15 ∧ 15 < (low w).v + (low t).v := by
  obtain ⟨u,v,_⟩ := ranks_bound (min_le_right (w/2) 16)
  obtain ⟨u',v',_⟩ := ranks_bound (min_le_right (t/2) 16)
  simp only [low,stage]
  by_cases hw : 32 ≤ w
  · rw [min_eq_right (by omega : 16 ≤ w/2),show right 16 = 15 by decide,show left 16 = 7 by decide]
    omega
  by_cases ht : 32 ≤ t
  · rw [min_eq_right (by omega : 16 ≤ t/2),show right 16 = 15 by decide,show left 16 = 7 by decide]
    omega
  omega

theorem high_pair (h : 64 ≤ w+t) :
    (high w).u + (high t).u < 15 ∧ 15 < (high w).v + (high t).v := by
  obtain ⟨h₁,h₂⟩ := low_pair h
  obtain ⟨_,h₃,_⟩ := low_bound w
  obtain ⟨_,h₄,_⟩ := low_bound t
  simp only [high,reverseState]
  omega

end QGCT.Gap.Slices.TwoCopy
