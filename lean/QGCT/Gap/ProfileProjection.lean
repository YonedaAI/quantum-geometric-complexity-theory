module

public import QGCT.Gap.ProfileRepair

/-!
# Three rows identify projections

A triple of assignments suffices to distinguish any nonprojection
from every input. Hence, from three rows onward, exact repair can
preserve the full scaled value on all small output pools at once.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n d b t : ℕ} {S : Pool n} {p : SubmodPrice n b} {f : BooleanFunction n}

def agrees (f : BooleanFunction n) (x : BitString n) : Finset (Fin n) :=
  univ.filter (fun i => x i = f x)

@[simp] theorem mem_agrees (f : BooleanFunction n) (x : BitString n) (i : Fin n) :
    i ∈ agrees f x ↔ x i = f x := by simp [agrees]

theorem triple_agrees (h : f ∈ hull 3 (inputs n)) (x y z : BitString n) :
    ∃ i, i ∈ agrees f x ∧ i ∈ agrees f y ∧ i ∈ agrees f z := by
  obtain ⟨_,⟨i,rfl⟩,he⟩ := mem_hull.mp h ![x,y,z]
  exact ⟨i,(mem_agrees _ _ _).mpr (congrFun he 0),
    (mem_agrees _ _ _).mpr (congrFun he 1),(mem_agrees _ _ _).mpr (congrFun he 2)⟩

theorem inputs_three (n : ℕ) : hull 3 (inputs n) = inputs n := by
  apply Set.Subset.antisymm _ (hull_extensive _ _)
  intro f hf
  obtain ⟨x,_,hx⟩ := exists_min_image univ (fun x => (agrees f x).card)
    (univ_nonempty (α := BitString n))
  obtain ⟨i,hi,_⟩ := triple_agrees hf x x x
  refine ⟨i,funext fun y => (mem_agrees f y i).mp ?_⟩
  let z : BitString n := fun j => decide (j ∈ agrees f x ∩ agrees f y)
  obtain ⟨j,h₁,h₂,h₃⟩ := triple_agrees hf x y z
  have ht : f z = true := ((mem_agrees _ _ _).mp h₃).symm.trans
    (decide_eq_true (mem_inter.mpr ⟨h₁,h₂⟩))
  have he : agrees f z = agrees f x ∩ agrees f y := by
    ext k
    rw [mem_agrees,ht]
    simp [z]
  have hm : agrees f z = agrees f x :=
    eq_of_subset_of_card_le (he ▸ inter_subset_left) (hx z (mem_univ _))
  exact (mem_inter.mp (he ▸ (hm.symm ▸ hi : i ∈ agrees f z))).2

theorem inputs_hull (n : ℕ) (hd : 3 ≤ d) : hull d (inputs n) = inputs n :=
  Set.Subset.antisymm ((hull_antitone hd _).trans (inputs_three n).le) (hull_extensive _ _)

theorem curve_lt {a b m : ℕ} (ha : a < b) (hb : b ≤ m) : curve m a < curve m b := by
  have hs := Nat.pow_lt_pow_left (show m-b < m-a by omega) (by decide : 2 ≠ 0)
  have ht := Nat.pow_le_pow_left (Nat.sub_le m a) 2
  unfold curve
  omega

theorem repair_small (hp : Sensitive d t p) (hd : 3 ≤ d) (hs : S.toFinset.card ≤ patternCount n d) :
    (t+1)*p.value S ≤ (repair hp).value S := by
  by_cases hx : S ⊆ inputs n
  · rw [Nat.eq_zero_of_le_zero ((p.mono hx).trans p.free.le),mul_zero]
    exact Nat.zero_le _
  have ht : patternCharge d (inputs n) < patternCharge d (S ∪ inputs n) := by
    apply curve_lt _ (patterns_bound d _)
    refine card_lt_card ⟨patterns_mono _ Set.subset_union_right,fun h => hx ?_⟩
    simpa only [inputs_hull n hd] using
      Set.subset_union_left.trans (patterns_subset.mp h)
  have hc := Nat.mul_le_mul_right (patternCount n d*b) ht
  rw [Nat.succ_mul] at hc
  have he : envelope d p (inputs n) = 0 :=
    Nat.eq_zero_of_le_zero ((envelope_le p (hull_extensive _ _)).trans p.free.le)
  have hm := Nat.mul_le_mul_left (t+1)
    (envelope_subset p ((Set.subset_union_left (s := S) (t := inputs n)).trans (hull_extensive d _)))
  have hh := hp.envelope_lower S
  have hl := Nat.mul_le_mul_right b hs
  simp only [repair,repaired,he,mul_zero,zero_add]
  omega

theorem repair_singleton_exact (hp : Sensitive d t p) (hd : 3 ≤ d) (f : BooleanFunction n) :
    (t+1)*p.value {f} ≤ (repair hp).value {f} :=
  repair_small hp hd (by simp only [Set.toFinset_singleton,card_singleton]; exact Nat.two_pow_pos _)

end QGCT.Gap.Slices
