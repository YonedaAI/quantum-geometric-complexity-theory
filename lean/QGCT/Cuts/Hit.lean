module

public import QGCT.Cuts.Gate

/-!
# Reading either side of a projection in a single experiment
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

def outcome (b g : BooleanFunction n) (a : Bool) : BooleanFunction n :=
  fun y => b y && (g y == a)

theorem outcome_mem (H : Finset (BitString n)) (b g : BooleanFunction n) (a : Bool) :
    outcome b g a ∈ finish H b g := by
  cases a
  · have h : outcome b g false = (fun y => b y && !g y) := by funext y; simp [outcome]
    rw [h]
    exact Set.mem_insert _ _
  have h : outcome b g true = (fun y => b y && g y) := by funext y; simp [outcome]
  rw [h]
  exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem hit (r : Row n) (H : Finset (BitString n)) (hr : r.points ⊆ R)
    {b g : BooleanFunction n} (hB : B ⊆ U) (hD : D ∈ axes U x)
    (hb : Match R b (flag B)) (hg : Match R g (probe U x D)) :
    jump (amount r H) B D ≤ change r H b g := by
  apply max_le _ (change_pos _ _ _ _)
  let a := probe U x D x
  have ht : amount r H (B ∩ D) ≤ r.value (finish H b g) := by
    have he : ∀ y ∈ r.points, flag (B ∩ D) y = outcome b g a y := by
      intro y hy
      rw [outcome,hb _ (hr hy),hg _ (hr hy)]
      by_cases h : y ∈ B
      · simp [flag,h,probe_iff hD (hB h),a]
        cases probe U x D y <;> cases probe U x D x <;> decide
      simp [flag,h]
    rw [amount,r.agree _ he]
    apply r.mono
    refine Set.insert_subset (outcome_mem H b g a) ?_
    exact fun _ hf => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hf))))
  rw [change,initial_zero r hr hb hg (probe_mem hD)]
  exact sub_le_sub ht le_rfl

def tag (U : Finset (BitString n)) (x : BitString n)
    (bd : Finset (BitString n) × Finset (BitString n)) : BitString n → Cell :=
  fun y => (flag bd.1 y,probe U x bd.2 y)

def event (R U : Finset (BitString n)) (x : BitString n)
    (bd : Finset (BitString n) × Finset (BitString n)) (a : BitString n → Cell) :=
  ∀ y ∈ R, a y = tag U x bd y

theorem tag_zero (h : B ⊆ R \ H) (x : BitString n) (D : Finset (BitString n)) :
    ∀ y ∈ H, (tag (R \ H) x (B,D) y).1 = false := by
  intro y hy
  simp [tag,flag,show y ∉ B from fun he => (mem_sdiff.mp (h he)).2 hy]

theorem tag_balanced (hx : x ∈ U) (hb : B ⊆ U) (hd : D ∈ axes U x)
    (h : Balanced U (tag U x (B,D))) : Typical U B D :=
  within (a := probe U x D x) h hb ((probes hx).oriented _ hd).1
    (fun _ _ => by simp [tag,flag]) (fun _ hy => probe_iff hd hy)

end QGCT.Cuts
