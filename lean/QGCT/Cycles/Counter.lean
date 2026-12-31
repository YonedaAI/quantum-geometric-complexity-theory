module

public import QGCT.Cycles.Switch

/-!
# A saturating counter with two tracks per value
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Coverage

/-- One port on either side of each counter location. -/
abbrev Track (k : ℕ) := Fin (k+1) × Bool

def level (x : Track k) := x.1.val

def atLevel (k n : ℕ) : Track k := (⟨min k n,by omega⟩,true)

def pair (x : Track k) : Track k :=
  if x.2 then x else
    if x.1.val=0 then x else (⟨x.1.val-1,by omega⟩,true)

/-- A horizontal switch is available exactly when no visible wire
belongs to A. It joins the right port of i to the left port of i+1. -/
def horizontal (k : ℕ) (A : Set α) : Stage α (Track k) where
  key := pair
  bit a x := if a∈A then x.2 else false

/-- A turn may be taken at any position but cannot change the level. -/
def turn (k : ℕ) : Stage α (Track k) where
  key x := (x.1,true)
  bit _ _ := false

def missed (A S : Set α) := if Disjoint A S then 1 else 0

theorem pair_formula (x : Track k) :
    level (pair x) = if x.2 then level x else level x-1 := by
  unfold pair level
  split_ifs <;> first | rfl | omega

theorem level_pair (x : Track k) :
    level (pair x) ≤ level x ∧ level x ≤ level (pair x)+1 := by
  rw [pair_formula]
  split <;> omega

theorem pair_same_side {x y : Track k} (hp : pair x=pair y) (hs : x.2=y.2) :
    level x=level y := by
  have h := congrArg level hp
  rw [pair_formula,pair_formula,hs] at h
  cases hy : y.2 with
  | true => simpa only [hy,ite_true] using h
  | false =>
    rw [hy] at h
    simp only [Bool.false_eq_true,ite_false] at h
    have ht := congrArg Prod.snd hp
    rw [pair,pair,hs,hy] at ht
    unfold level at h ⊢
    split_ifs at ht <;> first | contradiction | omega | simp [hs,hy] at ht

theorem horizontal_bound {A : Set α} {x y : Track k}
    (h : (horizontal k A).tag S x=(horizontal k A).tag S y) :
    level y ≤ level x + missed A S := by
  have hp : pair x=pair y := congrArg Prod.fst h
  unfold missed
  split
  · have hm := (level_pair x).1
    have hn := (level_pair y).2
    rw [hp] at hm
    omega
  rename_i hg
  obtain ⟨a,ha,hb⟩ := Set.not_disjoint_iff.mp hg
  have he := congrFun (congrArg Prod.snd h) a
  simp [Stage.tag,horizontal,ha,hb] at he
  simp [pair_same_side hp he]

theorem turn_preserves {x y : Track k} (h : (turn k).tag S x=(turn k).tag S y) :
    level x=level y := congrArg (fun z => z.1.1.val) h

theorem advance_one (k n : ℕ) (A S : Set α) :
    atLevel k (n+missed A S) ∈ reach S [horizontal k A, turn k] {atLevel k n} := by
  by_cases h : n<k ∧ Disjoint A S
  · let x : Track k := (⟨n+1,by omega⟩,false)
    refine ⟨x,⟨atLevel k n,rfl,?_⟩,?_⟩
    · apply Prod.ext
      · simp [horizontal,Stage.tag,atLevel,pair,x,Nat.min_eq_right h.1.le]
      funext a
      by_cases ha : a ∈ A
      · simp [Stage.tag,Set.disjoint_left.mp h.2 ha]
      simp [Stage.tag,horizontal,ha]
    simp [missed,h.2,turn,Stage.tag,x,atLevel,Nat.min_eq_right h.1]
  have he : atLevel k (n+missed A S)=atLevel k n := by
    unfold missed
    split
    · rename_i ha
      have ht : k≤n := Nat.le_of_not_gt fun hn => h ⟨hn,ha⟩
      simp [atLevel,Nat.min_eq_left ht,Nat.min_eq_left (show k≤n+1 by omega)]
    rfl
  rw [he]
  exact ⟨_,⟨_,rfl,rfl⟩,rfl⟩


end Coverage

end Switching

end QGCT.Cycles
