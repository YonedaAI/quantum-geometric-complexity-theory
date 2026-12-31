module

public import QGCT.Cycles.Count
public import QGCT.Cycles.RoutePrice

/-!
# Quadratic row bounds for thresholds of overlapping coverage counts

Lists allow repeated sets, implementing integer weights in unary. One
wire can occur in as many sets as desired. The fixed mark is still one
Boolean value on each row for that wire.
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

variable {t : ℕ}

def price (n t : ℕ) := (4*n+1)*(2*(n+1-t)+3)
def size (n t : ℕ) := (4*n+2)*(2*(n+1-t)+3)

abbrev depth (A : List (Set α)) (t : ℕ) := A.length+1-t

abbrev test (A : List (Set α)) (t : ℕ) := counter (depth A t) A

abbrev endTrack (A : List (Set α)) (t : ℕ) := atLevel (depth A t) (depth A t)

abbrev Rows (A : List (Set α)) (t : ℕ) := Row (bridge (test A t) (endTrack A t))

def pool (A : List (Set α)) (t : ℕ) : BinaryPool α (Rows A t) (Rows A t) :=
  program (test A t) (atLevel (depth A t) 0) (endTrack A t)

theorem track_count (k : ℕ) : Fintype.card (Track k)+1=2*k+3 := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin];omega

theorem count (A : List (Set α)) (t : ℕ) :
    Fintype.card (Rows A t) = size A.length t := by
  unfold Rows
  rw [row_card,test,counter_length,track_count,size,depth]
  ring

theorem size_bound (A : List (Set α)) (ht : 0<t) :
    Fintype.card (Rows A t) ≤ (4*A.length+2)*(2*A.length+3) := by
  rw [count,size]
  apply Nat.mul_le_mul_left
  omega

theorem minimum (A : List (Set α)) (K : Type*) [Field K] (S : Set α) (t : ℕ) :
    IsLeast (ranks K (pool A t) S) (price A.length t + if t≤hits A S then 1 else 0) := by
  have hb : base (test A t)=price A.length t := by
    rw [base,test,counter_length,track_count,depth,price]
    ring
  have hr := bridge_minimum (test A t) (atLevel (depth A t) 0) (endTrack A t) K S
  rw [hb,test,endTrack,path_iff] at hr
  have hh : depth A t ≤ misses A S ↔ ¬t≤hits A S := by
    have := total A S
    unfold depth
    omega
  by_cases e : t≤hits A S <;> simpa only [hh,e,not_true_eq_false,not_false_eq_true,
    ite_true,ite_false,pool,test,endTrack] using hr

theorem empty_cost (A : List (Set α)) (K : Type*) [Field K] (ht : 0<t) :
    IsLeast (ranks K (pool A t) ∅) (price A.length t) := by
  simpa [ht.not_ge] using minimum A K ∅ t

/-- Exact cost relative to the always visible partition. -/
theorem universal_coverage (A : List (Set α)) (ht : 0<t) :
    ∃ P : BinaryPool α (Rows A t) (Rows A t),
      (Fintype.card (Rows A t) ≤ (4*A.length+2)*(2*A.length+3)) ∧
      ∀ (K : Type*) [Field K], IsLeast (ranks K P ∅) (price A.length t) ∧
        ∀ S, IsLeast (ranks K P S) (price A.length t + if t≤hits A S then 1 else 0) :=
  ⟨pool A t, size_bound A ht, fun K _ => ⟨empty_cost A K ht,fun S => minimum A K S t⟩⟩


end Coverage

end Switching

end QGCT.Cycles
