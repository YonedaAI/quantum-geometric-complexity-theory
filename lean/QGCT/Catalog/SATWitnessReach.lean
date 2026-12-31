module

public import QGCT.Catalog.SATWitnessVerifier

/-!
# Reaching the far part of a framed SAT input is necessary

A verifier must distinguish two instances sharing the entire tagged
left side, using the same witness. If the head cannot reach the
right portion in time, every coin path gives the same output.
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

namespace Witness

open Parity

variable {r j a g q : ℕ}

open Coins

variable {P : MultiTapePTM k Bool Q} {w : List Bool} {v : ℝ}

open Trail Matrix

variable {x y : List Bool} {a₀ : Cfg k Bool Q x} {b₀ : Cfg k Bool Q y}

theorem step_le (M : MultiTapeTM k Bool Q) (a₀ : Cfg k Bool Q x) :
    (M.step a₀).inputPos.val ≤ a₀.inputPos.val+1 := by
  cases hq : a₀.state with
  | none => rw [step_of_halt hq]; omega
  | some q =>
    rw [step_inputPos_of_state hq,val_moveInputPos_eq_moveInputPosNat]
    apply Nat.le_add_of_sub_le
    exact (le_add_one_of_moveInputPosNat_eq a₀.inputPos.isLt rfl).1

theorem prefix_output (P : MultiTapePTM k Bool Q) (h : Face p true x y)
    (l : List Bool) (hs : a₀.inputPos.val+l.length ≤ p+1) (ha : Align a₀ b₀) :
    (P.stepCoins l a₀).output = (P.stepCoins l b₀).output := by
  induction l generalizing a₀ b₀ with
  | nil => exact (WorkOutputSnap.mk.inj ha.1).2.1
  | cons t l ih =>
    rw [List.length_cons] at hs
    have hh := ha.advance (move P t) h (decide_eq_true (by omega))
    exact ih (a₀ := (move P t).step a₀) (by have := step_le (move P t) a₀; omega) hh

theorem early (P : MultiTapePTM k Bool Q) (h : Face p true x y) (ht : T ≤ p) :
    rate P T x true = rate P T y true := by
  have ha : Align (P.toNTM.initCfg x) (P.toNTM.initCfg y) := by
    refine ⟨rfl,?_⟩
    change (1 : Fin (x.length+2)).val = (1 : Fin (y.length+2)).val
    simp
  have hh (u : BitString T) : answer P x u = answer P y u := by
    refine prefix_output P h _ ?_ ha
    rw [List.length_ofFn]
    change (1 : Fin (x.length+2)).val + T ≤ p+1
    simp only [Fin.val_one]
    omega
  simp only [rate,hh]

theorem Verifier.time_le (H : Verifier P d p q g T S v) (hv : v < 2/3) (hd : 0 < d) :
    gapLength p q ≤ T := by
  by_contra! ht
  let i : Mark p q := ⟨T,ht⟩
  have hw : T ≤ wall d i := by unfold wall Parity.cut; dsimp [i]; omega
  let u : BitString d := Pi.single ⟨0,hd⟩ 1
  have hy : Parity.target (u,u) = true := by
    simp [Parity.target,u,dotProduct_single]
    rfl
  have hn : Parity.target (u,(0 : BitString d)) = false := by
    simp [Parity.target]
    rfl
  obtain ⟨w,_,hc⟩ := H.complete _ hy
  have he : rate P T (pair p q w (u,u)) true =
      rate P T (pair p q w (u,0)) true :=
    early P (left w (u,u) (u,0) i) hw
  exact hv.not_ge (hc.trans (he.trans_le (H.sound _ hn w)))

theorem Verifier.product [Finite Q] (H : Verifier P d p q g T S (1/3))
    (hp : 0 < gapLength p q) (hd : 0 < d) :
    gapLength p q*d ≤ 34*((g+5)*(costBits k Q T S*T)) := by
  have hv : gapLength p q ≤ costBits k Q T S*T :=
    (H.time_le (by norm_num) hd).trans (Nat.le_mul_of_pos_left _ (bit_width _ _ _ _))
  refine (H.two_sided hp).le.trans ?_
  rw [mul_left_comm 34]
  exact Nat.mul_le_mul_left _ (by omega)


end Witness

end QGCT.Catalog.Split
