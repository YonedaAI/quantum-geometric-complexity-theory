module

public import QGCT.Cycles.Assignment
public import QGCT.Cycles.Ends

/-!
# The exact ordinary rank for a finite system of gate checks

Omitting one designated check must always admit a branch assignment.
The monotone circuit application omits its output check.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Checks

variable {V Q : Type*}

variable [Fintype Q]

def order (Q : Type*) [Fintype Q] := (univ : Finset Q).toList

@[simp] theorem order_nodup : (order Q).Nodup := nodup_toList _

@[simp] theorem order_complete (q : Q) : q∈order Q := by simp [order]

@[simp] theorem order_length : (order Q).length=Fintype.card Q := by simp [order]

def network (R : Rules α V Q) := close (stages R (order Q)) twist entry

def pool (R : Rules α V Q) := labels (network R) twist

variable [Fintype V]

def width (V Q : Type*) [Fintype V] [Fintype Q] :=
  2*Fintype.card V + 2*Fintype.card Q*(Fintype.card V+1)

def floorRank (V Q : Type*) [Fintype V] [Fintype Q] :=
  (2*Fintype.card Q+3)*width V Q

theorem width_card : Fintype.card (Rail V Q)=width V Q := by
  simp [Rail,width]
  ring

theorem pool_card (R : Rules α V Q) :
    Fintype.card (Row (network R))=(2*Fintype.card Q+4)*width V Q := by
  rw [Fintype.card_prod,Fintype.card_fin,width_card,network,close_length,stages_length,order_length]

theorem floorRank_eq (R : Rules α V Q) :
    floorRank V Q=(stages R (order Q)).length.succ * Fintype.card (Rail V Q) := by
  rw [floorRank,stages_length,order_length,width_card]

variable {R : Rules α V Q} {K : Type*} [Field K]

theorem feasible_iff :
    floorRank V Q ∈ ranks K (pool R) S ↔ Feasible R S := by
  rw [floorRank_eq R]
  constructor
  · intro h
    obtain ⟨w,hw,ht⟩ := close_transfer (D:=stages R (order Q)) (a:=entry) (π:=twist)
      h (seed (K:=K))
    simp only [twist_entry] at ht
    exact feasible_of_pure hw order_nodup order_complete (pure_of_rescale ht)
  rintro ⟨b,hb,hp⟩
  obtain ⟨v,hv,he⟩ := stages_route (H:=fun _ => True) order_nodup order_complete hb
    (fun q _ => hp q)
  exact hv.exact_close (a:=entry) (π:=twist) (fun i => by
    rw [twist_entry]
    exact he i (by cases i <;> trivial)) K

theorem omit_one (R : Rules α V Q) (S : Set α) (q : Q) {b : V → Bool}
    (hb : Allowed R S b) (hp : ∀ r, r≠q → Pass R b r) (K : Type*) [Field K] :
    ∃ r ∈ ranks K (pool R) S, r ≤ floorRank V Q+1 := by
  rw [floorRank_eq R]
  obtain ⟨v,hv,he⟩ := stages_route (H:=fun r => r≠q) order_nodup order_complete hb hp
  apply hv.almost_close (a:=entry) (π:=twist) (.inr q)
  intro i hi
  rw [twist_entry]
  apply he
  cases i with
  | inl => trivial
  | inr r => exact fun h => hi (congrArg Sum.inr h)

theorem floor_le {r : ℕ} (h : r∈ranks K (pool R) S) : floorRank V Q ≤ r := by
  have hh := compulsory h
  simpa only [network,close_length,floorRank_eq R,Nat.succ_eq_add_one] using hh

/-- The same pool works over every field and for all visible subsets. -/
theorem check_minimum (R : Rules α V Q) (S : Set α) (q : Q) {b : V → Bool}
    (hb : Allowed R S b) (hp : ∀ r, r≠q → Pass R b r) (K : Type*) [Field K] :
    IsLeast (ranks K (pool R) S) (floorRank V Q + if Feasible R S then 0 else 1) := by
  split
  · rename_i h
    rw [add_zero]
    exact ⟨feasible_iff.mpr h,fun _ hr => floor_le hr⟩
  rename_i h
  have hl (r) (hr : r∈ranks K (pool R) S) : floorRank V Q+1≤r :=
    lt_of_le_of_ne (floor_le hr) (fun e => h (feasible_iff.mp (e.symm ▸ hr)))
  obtain ⟨r,hr,h'⟩ := omit_one R S q hb hp K
  exact ⟨(le_antisymm h' (hl r hr)) ▸ hr,hl⟩

end Checks

end Switching

end QGCT.Cycles
