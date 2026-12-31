module

public import QGCT.Catalog.SATCoinLaw

/-!
# A time–space tradeoff for CSLib bounded-error SAT

For a fixed finite-state machine the snapshot width is at most a
constant times space plus one. Thus a length-dependent affine time
and space budget must pay a quadratic product up to a logarithm.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Coins

open Parity

variable {P : MultiTapePTM k Bool Q} {q j a : ℕ}

open Asymptotics Filter

def weight (t s : ℕ → ℕ) (m : ℕ) :=
  (m.size+4)*((s m+1)*(t m+1))

theorem width (k : ℕ) (Q : Type) (T S : ℕ) :
    costBits k Q T S ≤ (Nat.size (3*(Nat.card Q+1)) + (3*k+2))*(S+1) := by
  have hu := (snapshotBitBudget_mono k Q (min_le_left S (k*(T+1)))).trans
    (snapshotBitBudget_le k Q S)
  rw [Nat.add_mul]
  exact hu.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _)

variable {t s : ℕ → ℕ}

private theorem reorder (a b c e f g : ℕ) :
    a*b*(c*(e*f)*(e*g)) = a*c*e^2*(b*(f*g)) := by ring

theorem required (H : (sat.language : Set (List Bool)) ∈ BPTISP encBits t s) :
    ∃ C : ℕ, ∀ m : ℕ, 86016 ≤ m → m^2 ≤ C*weight t s m := by
  obtain ⟨a,b,k,Q,hQ,P,h⟩ := mem_BPTISP_iff.mp H
  let K := Nat.size (3*(Nat.card Q+1)) + (3*k+2)
  let A := a+b+1
  refine ⟨8192*K*A^2,fun m hm => ?_⟩
  have hh : P.DecidesWithBoundedErrorInTimeAndSpace encBits sat.language
      (fun x => a*t x.length+b) (fun x => a*s x.length+b) := h
  have ht : a*t m+b ≤ A*(t m+1) := by unfold A; nlinarith
  have hs : a*s m+b+1 ≤ A*(s m+1) := by unfold A; nlinarith
  have hb : costBits k Q (a*t m+b) (a*s m+b) ≤ K*(A*(s m+1)) :=
    (width _ _ _ _).trans (Nat.mul_le_mul_left _ hs)
  have hd := decider (t := fun n => a*t n+b) (s := fun n => a*s n+b) hh hm
  exact hd.trans ((Nat.mul_le_mul_left (8192*(m.size+4)) (Nat.mul_le_mul hb ht)).trans_eq
    (reorder 8192 (m.size+4) K A (s m+1) (t m+1)))

theorem obstruction (h : ∀ C : ℕ, ∃ m : ℕ, 86016 ≤ m ∧ C*weight t s m < m^2) :
    (sat.language : Set (List Bool)) ∉ BPTISP encBits t s := by
  intro H
  obtain ⟨C,hC⟩ := required H
  obtain ⟨m,hm,he⟩ := h C
  exact he.not_ge (hC m hm)

theorem littleO (h : (fun m => (weight t s m : ℝ)) =o[atTop] (fun m => (m:ℝ)^2)) :
    (sat.language : Set (List Bool)) ∉ BPTISP encBits t s := by
  apply obstruction
  intro C
  have hc : 0 < (C:ℝ)+1 := by positivity
  obtain ⟨m,hm,ht⟩ := ((eventually_ge_atTop 86016).and
    (h.def (show (0:ℝ) < ((C:ℝ)+1)⁻¹ by positivity))).exists
  refine ⟨m,hm,?_⟩
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)] at ht
  have hp : 0 < (m:ℝ)^2 := by
    have hm' : 0 < m := by omega
    positivity
  have hu := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg C)
  have hv : (C:ℝ) * (weight t s m : ℝ) < (m:ℝ)^2 := by
    refine hu.trans_lt ?_
    rw [← mul_assoc,← div_eq_mul_inv]
    exact mul_lt_of_lt_one_left hp ((div_lt_one hc).mpr (by linarith))
  exact_mod_cast hv


end Coins

end QGCT.Catalog.Split
