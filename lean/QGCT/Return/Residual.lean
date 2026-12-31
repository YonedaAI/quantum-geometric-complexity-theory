module

public import QGCT.Return.Decomposition
public import QGCT.Return.Optimum

/-!
# The least return rank is zero or the entire number of time layers
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
open scoped Fin.CommRing
variable {I K X α : Type*} [Fintype I] [DecidableEq I] [Field K]
    {L : ℕ} [NeZero L] {t : I → Fin L} {A : Matrix I I K}

variable [Fintype X] [DecidableEq X]
    {D : Network α X} {s z : X} {S : Set α}

def Respects (D : Network α X) (s z : X) (S : Set α) (U : GL (Sites D z) K) :=
  LabelSupport ((program D s z).source S) ((program D s z).target S) U.val

def residual (D : Network α X) (z : X) (U : GL (Sites D z) K) :=
  U.val ^ lap D z - 1

theorem shift {U : GL (Sites D z) K} (h : Respects D s z S U) :
    (residual D z U).rank + lap D z * base D = lap D z * (U.val - 1).rank := by
  have hg : Graded (L:=lap D z) Prod.fst U.val := cylinder_grade h
  have he := rank_identity hg
  have hb : base D = (bridge D z).length * Fintype.card (Option X) := by simp [base]
  have hc : Fintype.card (Sites D z) = lap D z * Fintype.card (Option X) := by
    simp only [Sites,Row,Fintype.card_prod,Fintype.card_fin,lap]
  unfold residual
  rw [← he,hc,hb]
  simp only [lap,Nat.add_sub_cancel]
  ring

def TurnRanks (K : Type*) [Field K] (D : Network α X) (s z : X) (S : Set α) :=
  {r : ℕ | ∃ U : GL (Sites D z) K, Respects D s z S U ∧ (residual D z U).rank = r}

theorem turn_minimum (K : Type*) [Field K] (D : Network α X) (s z : X) (S : Set α) :
    IsLeast (TurnRanks K D s z S) (if z ∈ reach S D {s} then 0 else lap D z) := by
  have hn := bridge_minimum D s z K S
  rw [show (if z ∈ reach S D {s} then 0 else lap D z) =
    lap D z * (if z ∈ reach S D {s} then 0 else 1) by split <;> simp]
  constructor
  · obtain ⟨U,hu,hr⟩ := hn.1
    have ht : Respects D s z S U := hu
    refine ⟨U,ht,?_⟩
    have he := shift ht
    rw [hr,Nat.mul_add] at he
    omega
  rintro _ ⟨U,h,rfl⟩
  have hl := Nat.mul_le_mul_left (lap D z) (hn.2
    (show (U.val-1).rank ∈ ranks K (program D s z) S from ⟨U,h,rfl⟩))
  rw [Nat.mul_add,← shift h] at hl
  omega
end QGCT.Return
