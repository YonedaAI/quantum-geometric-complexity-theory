module

public import QGCT.Catalog.SATCoinCode

/-!
# Amortizing all cuts on the same ordinary coin list

Every input-head movement crosses at most one of the chosen cuts.
The estimate applies to each trajectory before any averaging, with
the same ordinary coin list at every cut.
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

open Trail

variable {P : MultiTapePTM k Bool Q} {x y z ca cb cc : List Bool}
  {a : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {e : Bool} {i : Addr} {σ : Addr → Bool}

def moved (M : MultiTapeTM k Bool Q) (a : Cfg k Bool Q x) : ℕ :=
  if a.inputPos.val = (M.step a).inputPos.val then 0 else 1

def moves (P : MultiTapePTM k Bool Q) (a : Cfg k Bool Q x) : List Bool → ℕ
  | [] => 0
  | e :: ca => moved (move P e) a + moves P ((move P e).step a) ca

theorem moves_le (P : MultiTapePTM k Bool Q) (a : Cfg k Bool Q x) (ca : List Bool) :
    moves P a ca ≤ ca.length := by
  induction ca generalizing a with
  | nil => exact le_rfl
  | cons f ca ih =>
    rw [moves,List.length_cons,add_comm _ 1]
    exact add_le_add (by unfold moved; split <;> omega) (ih _)

theorem sole_cut (hs : Trail.side p a ≠ Trail.side p (M.step a)) :
    p = min a.inputPos.val (M.step a).inputPos.val := by
  have hm : (M.step a).inputPos.val-1 ≤ a.inputPos.val ∧
      a.inputPos.val ≤ (M.step a).inputPos.val+1 := by
    cases hq : a.state with
    | none => rw [step_of_halt hq]; omega
    | some q =>
      rw [step_inputPos_of_state hq,val_moveInputPos_eq_moveInputPosNat]
      exact le_add_one_of_moveInputPosNat_eq a.inputPos.isLt rfl
  unfold Trail.side at hs
  by_cases h₁ : a.inputPos.val ≤ p <;> by_cases h₂ : (M.step a).inputPos.val ≤ p <;>
    simp only [h₁,h₂,decide_true,decide_false] at hs <;> first | contradiction | omega

variable {I : Type} [Fintype I] {f : I → ℕ}

theorem sum_jump (hf : Function.Injective f) (M : MultiTapeTM k Bool Q)
    (a : Cfg k Bool Q x) :
    ∑ i, (jump M (f i) a).length ≤ moved M a := by
  by_cases h : ∃ i, Trail.side (f i) a ≠ Trail.side (f i) (M.step a)
  · obtain ⟨i,hi⟩ := h
    have hp : a.inputPos.val ≠ (M.step a).inputPos.val := by
      intro h
      exact hi (by rw [Trail.side,Trail.side,h])
    rw [sum_eq_single_of_mem i (mem_univ _) ?_,jump,ite_eq_right hi,moved,ite_eq_right hp]
    · exact le_rfl
    intro j _ hj
    have he : Trail.side (f j) a = Trail.side (f j) (M.step a) := by
      by_contra hh
      exact hj (hf ((sole_cut hh).trans (sole_cut hi).symm))
    rw [jump,ite_eq_left he,List.length_nil]
  push Not at h
  simp [jump,h]

theorem sum_scan (hf : Function.Injective f) (P : MultiTapePTM k Bool Q)
    (a : Cfg k Bool Q x) (ca : List Bool) :
    ∑ i, (scan P (f i) a ca).length ≤ moves P a ca := by
  induction ca generalizing a with
  | nil => simp [scan,moves]
  | cons e ca ih =>
    simp only [scan,List.length_append,sum_add_distrib,moves]
    exact add_le_add (sum_jump hf _ _) (ih _)


end Coins

end QGCT.Catalog.Split
