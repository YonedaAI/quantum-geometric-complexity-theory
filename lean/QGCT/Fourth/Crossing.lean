module

public import QGCT.Fourth.Budget
public import QGCT.First.Motion

/-!
# Productive crossings that read exactly the declared work tapes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Fourth

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First
open QGCT.Transit (Edit Forbidden marks bans prevents limited)
variable {d : Desc} {r : Entry} {i n t : ℕ}

def takes (d : Desc) (a : Option ℕ) (r : Entry) :=
  used d a r ∧ r.1.work.length = d.tapes

def passes (d : Desc) (s : ℕ) (r : Entry) :=
  takes d (some s) r ∧ r.2.inputTape = .pos ∧ r.2.state ≠ none

def adequate (d : Desc) (c : SCfg) := c.workTapes.length = d.tapes

theorem maintains {c : SCfg} {x : List ℕ} (h : adequate d c) :
    adequate d (Universal.step d x c).1 := by
  unfold Universal.step
  split
  · exact h
  split
  · exact h
  exact (Transit.count ..).trans h

theorem bounded {s : ℕ} {c : SCfg} {x : List ℕ} (hn : ¬∃ r, passes d s r)
    (ht : adequate d c) (hc : trapped c) (hx : inputSymbol x 2 = some s) :
    trapped (Universal.step d x c).1 := by
  rw [trapped,Universal.step]
  split
  · exact hc
  next q hq =>
    have hp : c.inputPos ≤ 2 := hc.resolve_right (by simp [hq])
    split
    · exact .inr rfl
    next r hr =>
      obtain ⟨hm,hk⟩ := locate_spec (d:=d) (k:=c.key x q) (r:=r) hr
      dsimp only [Act.apply]
      by_cases hs : r.2.state = none
      · exact .inr hs
      left
      cases h : r.2.inputTape with
      | zero => exact hp
      | neg_one => simp only [moveInput]; omega
      | one =>
        have ht' : c.inputPos ≠ 2 := by
          intro he
          apply hn
          refine ⟨r,⟨⟨hm,?_,Or.inl hs⟩,?_⟩,h,hs⟩
          · rw [hk,SCfg.key,he,hx]
          rw [hk,SCfg.key,List.length_map]
          exact ht
        simp only [moveInput]
        split <;> omega

theorem blocked {s : ℕ} (hn : ¬∃ r, passes d s r) (x y : List ℕ)
    (hx : inputSymbol x 2 = some s) (agree : ∀ p ≤ 2, inputSymbol x p = inputSymbol y p) (t : ℕ) :
    (stepOut d x)^[t] (init d,[]) = (stepOut d y)^[t] (init d,[]) ∧
      let c := ((stepOut d x)^[t] (init d,[])).1
      adequate d c ∧ trapped c := by
  induction t with
  | zero => exact ⟨rfl,show adequate d (init d) by simp [adequate,init],.inl (Nat.le_succ 1)⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',←ih.1]
    refine ⟨?_,maintains ih.2.1,bounded hn ih.2.1 ih.2.2 hx⟩
    have hc := ih.2.2
    generalize (stepOut d x)^[t] (init d,[]) = a at *
    rcases a with ⟨c,out⟩
    rcases hc with hp|hs
    · simp only [stepOut,step_eq_stepWith,agree c.inputPos hp]
    rw [stepOut_of_state_eq_none hs,stepOut_of_state_eq_none hs]

theorem crossing (h : Matches sat 4 i) (b : Bool) :
    ∃ r, passes (descAt i) (eBit b) r := by
  by_contra hn
  obtain ⟨yes,no⟩ := First.through_four h b
  have hh := blocked hn [1,eBit b,1,0] [1,eBit b,0,0] rfl
    (by intro p hp; interval_cases p <;> rfl) (Ladner.clock i 4)
  apply no
  rw [Accepts,simulate,←hh.1]
  exact yes
end QGCT.Fourth
