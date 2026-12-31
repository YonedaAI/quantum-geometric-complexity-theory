module

public import QGCT.Cycles.GateRules

/-!
# One binary mark per wire realizes a monotone gate system at polynomial size

For g vertices and p hyperedges, the construction has
(2p+6)(2g+2(p+1)(g+1)) rows. The same pair of labeled maps realizes the
ordinary correction rank simultaneously for all fields and visible sets.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Closure

variable {V P : Type*}

open Checks

variable {C : Gates α V P} {b : V → Bool} {p : P}

variable [Fintype V] [Fintype P]

abbrev Gates.rows (C : Gates α V P) := Row (network C.rules)

def Gates.labels (C : Gates α V P) := pool C.rules

def railCount (g p : ℕ) := 2*g + 2*(p+1)*(g+1)

def size (g p : ℕ) := (2*p+6)*railCount g p

def baseline (g p : ℕ) := (2*p+5)*railCount g p

def Gates.cost (C : Gates α V P) (S : Set α) :=
  baseline (Fintype.card V) (Fintype.card P) + if C.accepts S then 1 else 0

theorem Gates.row_count (C : Gates α V P) :
    Fintype.card C.rows = size (Fintype.card V) (Fintype.card P) := by
  change Fintype.card (Row (network C.rules)) = _
  rw [pool_card,size,railCount,width,Fintype.card_option]
  ring

theorem Gates.rank_min (C : Gates α V P) (K : Type*) [Field K] (S : Set α) :
    IsLeast (ranks K C.labels S) (C.cost S) := by
  obtain ⟨hb,hp⟩ := C.fallback S
  have h := check_minimum C.rules S none hb hp K
  have he : floorRank V (Option P)=baseline (Fintype.card V) (Fintype.card P) := by
    rw [floorRank,baseline,railCount,width,Fintype.card_option]
    ring
  simp only [rules_iff,ite_not,he] at h
  unfold labels cost
  convert! h using 2

/-- The excess over the empty marking is literally the output bit when
no output is forced from empty input. -/
theorem Gates.excess (C : Gates α V P) (h : ¬ C.accepts ∅) (S : Set α) :
    C.cost S - C.cost ∅ = if C.accepts S then 1 else 0 := by
  simp [cost,h]

omit [Fintype V] [Fintype P] in
theorem size_bound (g p : ℕ) : size g p ≤ 12*(g+p+1)^3 := by
  have h : railCount g p ≤ 2*(g+p+1)^2 := by
    rw [show 2*(g+p+1)^2 = railCount g p + 2*(g*g+g*p+p*p+p) from by
      unfold railCount
      ring]
    omega
  calc
    _ ≤ (6*(g+p+1))*(2*(g+p+1)^2) := Nat.mul_le_mul (by omega) h
    _ = _ := by ring

omit [Fintype V] [Fintype P] in
theorem binary_size_bound (g p : ℕ) (hp : p≤2*g) : size g p ≤ 24*(g+1)^3 := by
  have h : railCount g p ≤ 4*(g+1)^2 := by
    calc
      _ ≤ 2*g+2*(2*g+1)*(g+1) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
          (Nat.succ_le_succ hp))) _
      _ ≤ _ := by
        rw [show 4*(g+1)^2 = 2*g+2*(2*g+1)*(g+1)+2 by ring]
        omega
  calc
    _ ≤ (6*(g+1))*(4*(g+1)^2) := Nat.mul_le_mul (by omega) h
    _ = _ := by ring

theorem Gates.polynomial (C : Gates α V P) :
    Fintype.card C.rows ≤ 12*(Fintype.card V + Fintype.card P + 1)^3 := by
  rw [row_count]
  exact size_bound _ _

end Closure

end Switching

end QGCT.Cycles
