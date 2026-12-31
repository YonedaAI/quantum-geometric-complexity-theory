module

public import QGCT.Cycles.CutRank

/-!
# Exact binary-mark rank for a temporal reachability test
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

variable [Fintype X] [DecidableEq X]

def program (D : Network α X) (s t : X) := labels (bridge D t) (exchange s)
def base (D : Network α X) := (2*D.length+1)*(Fintype.card X+1)

omit [DecidableEq X] in
theorem row_card (D : Network α X) (t : X) :
    Fintype.card (Row (bridge D t)) = (2*D.length+2)*(Fintype.card X+1) := by
  simp [Row]

/-- The same binary marks work simultaneously for all visible sets and
fields. Reachability permits the lower price. Failure costs one more rank. -/
theorem bridge_minimum (D : Network α X) (s t : X) (K : Type*) [Field K] (S : Set α) :
    IsLeast (ranks K (program D s t) S)
      (base D + if t∈reach S D {s} then 0 else 1) := by
  have hb : base D = (bridge D t).length*Fintype.card (Option X) := by simp [base]
  unfold program
  rw [hb]
  split
  · rename_i h
    have hh : Conserves (bridge D t) (exchange s) S (Option X) :=
      (bridge_route h).conserves (exchange_involutive s)
    obtain ⟨r,hr,he⟩ := hh.upper K
    rw [Nat.add_mul,one_mul] at he
    have hl := compulsory hr
    rw [add_zero]
    refine ⟨?_,fun _ hz => compulsory hz⟩
    rwa [show _ = r from le_antisymm hl (by omega)]
  rename_i h
  have hh {r} (hr : r∈ranks K (labels (bridge D t) (exchange s)) S) :=
    extra hr (some s) none (exchange_none s) (bridge_obstruction h)
  obtain ⟨r,hr,he⟩ := (conserve_merged (bridge D t) s S).upper K
  rw [Nat.add_mul,one_mul] at he
  have ht : Fintype.card (Option X)=Fintype.card X+1 := Fintype.card_option
  have hl := hh hr
  refine ⟨?_,fun _ hz => hh hz⟩
  rwa [show _ + 1 = r from le_antisymm hl (by omega)]

theorem baseline (D : Network α X) (s t : X) (K : Type*) [Field K]
    (h : t∈reach ∅ D {s}) : IsLeast (ranks K (program D s t) ∅) (base D) := by
  simpa only [ite_eq_left h,add_zero] using bridge_minimum D s t K ∅


end Switching

end QGCT.Cycles
