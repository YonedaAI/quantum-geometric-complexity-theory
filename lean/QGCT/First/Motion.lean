module

public import QGCT.First.Start

/-!
# A change at position three forces an active move at position two
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.First

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix

def Moves (d : Desc) (s : ℕ) (r : Entry) :=
  used d (some s) r ∧ r.2.inputTape = .pos ∧ r.2.state ≠ none

def trapped (c : SCfg) := c.inputPos ≤ 2 ∨ c.state = none

theorem advance_cost {s : ℕ} {d : Desc} {r : Entry} (h : Moves d s r) :
    13 + 4*s ≤ fee r := by
  simp only [fee,ite_eq_left h.1.2.2,keyFee,h.1.2.1,moveFee,h.2.1,ite_true]
  omega

theorem invariant {s : ℕ} {d : Desc} (hn : ¬ ∃ r, Moves d s r)
    {c : SCfg} (hc : trapped c) {x : List ℕ} (hx : inputSymbol x 2 = some s) :
    trapped (Universal.step d x c).1 := by
  rw [trapped,Universal.step]
  split
  · exact hc
  next q hq =>
    have hp : c.inputPos ≤ 2 := hc.resolve_right (by simp [hq])
    split
    · exact Or.inr rfl
    next r hr =>
      obtain ⟨hm,hk⟩ := locate_spec (d:=d) (k:=c.key x q) (r:=r) hr
      dsimp only [Act.apply]
      by_cases hs : r.2.state = none
      · exact Or.inr hs
      left
      cases h : r.2.inputTape with
      | zero => exact hp
      | neg_one => simp only [moveInput]; omega
      | one =>
        have ht : c.inputPos ≠ 2 := by
          intro he
          apply hn
          refine ⟨r,⟨hm,?_,Or.inl hs⟩,h,hs⟩
          rw [hk,SCfg.key,he,hx]
        simp only [moveInput]
        split <;> omega

theorem no_crossing {s : ℕ} {d : Desc} (hn : ¬ ∃ r, Moves d s r)
    (x y : List ℕ) (hx : inputSymbol x 2 = some s)
    (agree : ∀ p ≤ 2, inputSymbol x p = inputSymbol y p) (t : ℕ) :
    (stepOut d x)^[t] (init d,[]) = (stepOut d y)^[t] (init d,[]) ∧
      trapped ((stepOut d x)^[t] (init d,[])).1 := by
  induction t with
  | zero => exact ⟨rfl,Or.inl (by exact Nat.le_succ 1)⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',←ih.1]
    refine ⟨?_,invariant hn ih.2 hx⟩
    have hc := ih.2
    generalize (stepOut d x)^[t] (init d,[]) = a at *
    rcases a with ⟨c,out⟩
    rcases hc with hp|hs
    · simp only [stepOut,step_eq_stepWith,agree c.inputPos hp]
    rw [stepOut_of_state_eq_none hs,stepOut_of_state_eq_none hs]

theorem must_move {s : ℕ} {d : Desc} {t : ℕ}
    (yes : Accepts d [1,s,1,0] t) (no : ¬ Accepts d [1,s,0,0] t) :
    ∃ r, Moves d s r := by
  by_contra hn
  have hh := no_crossing (s:=s) hn [1,s,1,0] [1,s,0,0] rfl
    (by intro p hp; interval_cases p <;> rfl) t
  apply no
  rw [Accepts, simulate,←hh.1]
  exact yes

theorem through_four {i : ℕ} (h : Matches sat 4 i) (b : Bool) :
    Accepts (descAt i) [1,eBit b,1,0] (Ladner.clock i 4) ∧
      ¬ Accepts (descAt i) [1,eBit b,0,0] (Ladner.clock i 4) :=
  ⟨(matched h (by simp : [true,b,true,false].length ≤ 4)).mpr (four_yes b),
    mt (matched h (by simp : [true,b,false,false].length ≤ 4)).mp (four_no b)⟩
end QGCT.First
