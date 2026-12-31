module

public import QGCT.Cycles.ProfileMatching
public import QGCT.Cycles.RowLower
public import QGCT.Cycles.Events
public import Mathlib.Algebra.Field.ULift

/-!
# One unit of rank detects failure of simultaneous matching

The same normalized pool prices all visible restrictions over all
fields. No assumption on the number of marks or their dependencies
enters this statement.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Profiles

open Marking
variable {I K : Type*}

open Contract

variable [Fintype I] [Nonempty I]

def order (I : Type*) [Fintype I] := (univ : Finset I).toList

def network (D : Tables α I) := close (stages D (order I)) twist entry

def differs (D : Tables α I) (S : Set α) := ¬ Balanced D S

def floorRank (D : Tables α I) := (network D).length * Fintype.card (Track I)

def base (D : Tables α I) := expense (network D)

def rows (D : Tables α I) := Fintype.card (Track I) + base D

variable {D : Tables α I} [Field K]

theorem floor_eq (D : Tables α I) :
    floorRank D=((stages D (order I)).length+1) * Fintype.card (Track I) := by
  simp only [floorRank,network,close_length]

theorem floor_iff :
    floorRank D ∈ ranks K (labels (network D) twist) S ↔ Balanced D S := by
  rw [floor_eq]
  constructor
  · intro h
    obtain ⟨w,hw,ht⟩ := close_transfer (D:=stages D (order I)) (a:=entry) (π:=twist)
      h (seed (K:=K))
    simp only [twist_entry] at ht
    exact match_of_pure (nodup_toList _) hw ht
  intro hb
  obtain ⟨v,hv,he⟩ := exact_route hb (order I)
  exact hv.exact_close (a:=entry) (π:=twist)
    (fun i => (he i trivial).trans (twist_entry i).symm) K

theorem fallback (D : Tables α I) (S : Set α) (K : Type*) [Field K] :
    ∃ r ∈ ranks K (labels (network D) twist) S, r ≤ floorRank D+1 := by
  rw [floor_eq]
  obtain ⟨v,hv,he⟩ := fallback_route (L:=order I) D S (nodup_toList _)
    (fun i => by simp [order])
  apply hv.almost_close (a:=entry) (π:=twist) none
  rintro (_|i) hi
  · contradiction
  exact he i

theorem price (D : Tables α I) (K : Type*) [Field K] (S : Set α) :
    IsLeast (ranks K (labels (network D) twist) S)
      (floorRank D + if differs D S then 1 else 0) := by
  split
  · rename_i hd
    have hl (r) (hr : r∈ranks K (labels (network D) twist) S) : floorRank D+1≤r :=
      lt_of_le_of_ne (compulsory hr) (fun e => hd (floor_iff.mp (e.symm ▸ hr)))
    obtain ⟨r,hr,h'⟩ := fallback D S K
    exact ⟨(le_antisymm h' (hl r hr)) ▸ hr,hl⟩
  rename_i h
  rw [add_zero]
  exact ⟨floor_iff.mpr (not_not.mp h),fun _ hr => compulsory hr⟩

universe u

theorem linear_price (D : Tables α I) :
    ∃ E : Form α (Fin (rows D)), ∀ (K : Type u) [Field K],
      Realizes K E.pool (base D) (differs D) := by
  unfold rows base
  obtain ⟨P,hp⟩ := Contract.compress.{u} (network D) twist
  have hm (K : Type u) [Field K] : Realizes K P (base D) (differs D) :=
    fun S => hp K S _ (price D K S)
  obtain ⟨E,he⟩ := normalized (hm (ULift.{u} ℚ) Set.univ).1
  refine ⟨E,fun K _ S => ?_⟩
  rw [same_ranks (he S)]
  exact hm K S

end Profiles

end Switching

end QGCT.Cycles
