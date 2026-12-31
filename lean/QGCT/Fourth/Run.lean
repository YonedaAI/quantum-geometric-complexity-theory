module

public import QGCT.Fourth.Keys

/-!
# Productive transitions on a configuration with output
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
open QGCT.Transit (observed)
variable {c : SCfg} {x y o : List ℕ} {b : Option ℕ} {a e : Entry}

def fires (d : Desc) (c : SCfg) (b : Option ℕ) (a : Entry) :=
  ∃ q, c.state = some q ∧ locate d ⟨q,b,c.workTapes.map Tape.read⟩ = some a ∧ Live a.2

def fresh (d : Desc) (c : SCfg) :=
  c.state = some d.q₀ ∧ c.workTapes.map Tape.read = (init d).workTapes.map Tape.read

theorem fires.takes (h : fires d c b a) (hc : adequate d c) : takes d b a := by
  obtain ⟨_,_,hh,hl⟩ := h
  obtain ⟨hm,hk⟩ := locate_spec hh
  exact ⟨⟨hm,by rw [hk],hl⟩,by rw [hk,List.length_map];exact hc⟩

theorem complete (d : Desc) : adequate d (init d) := by simp [adequate,init]

theorem fires.place (h : fires d c b a) (hi : fires d (init d) b e) (he : a.1 = e.1) :
    fresh d c := by
  obtain ⟨q,hq,ha,_⟩ := h
  obtain ⟨q',hq',hb,_⟩ := hi
  rw [(locate_spec ha).2,(locate_spec hb).2] at he
  change some d.q₀ = some q' at hq'
  simp only [Key.mk.injEq] at he
  exact ⟨hq.trans ((congrArg some he.1).trans hq'.symm),he.2.2⟩

theorem fires.again (h : fires d (init d) b a) (hc : fresh d c) : fires d c b a := by
  obtain ⟨q,hq,ha,hl⟩ := h
  exact ⟨q,hc.1.trans hq,by rw [hc.2];exact ha,hl⟩

def runAct (c : SCfg) (b : Option ℕ) (a : Entry) : SCfg :=
  ⟨a.2.state,moveInput c.inputPos b a.2.inputTape,applyTapes c.workTapes a.2.workTapes⟩

theorem correct_width (hc : adequate d c) (b : Option ℕ) (a : Entry) :
    adequate d (runAct c b a) := (Transit.count ..).trans hc

theorem fires.out (h : fires d c b a) (hx : inputSymbol x c.inputPos = b) :
    Universal.step d x c = (runAct c b a,a.2.output) := by
  obtain ⟨_,hq,ha,_⟩ := h
  rw [step_eq_stepWith,hx,stepWith,hq]
  unfold locate at ha
  simp only [ha,runAct]

theorem fires.next (h : fires d c b a) (hx : inputSymbol x c.inputPos = b) :
    observed d x (t+1) c o ↔
      observed d x t (runAct c b a) (o ++ a.2.output.toList) := by
  simp only [observed,Function.iterate_succ_apply,stepOut,h.out hx]

theorem idle (hn : ¬∃ a, fires d c b a) (hx : inputSymbol x c.inputPos = b) :
    (Universal.step d x c).1.state = none ∧ (Universal.step d x c).2 = none := by
  rw [step_eq_stepWith,hx,stepWith]
  split
  next h => exact ⟨h,rfl⟩
  next q h =>
    split
    · exact ⟨rfl,rfl⟩
    next a ha =>
      have hl : ¬Live a.2 := fun hh => hn ⟨a,q,h,ha,hh⟩
      exact ⟨not_not.mp (not_or.mp hl).1,not_not.mp (not_or.mp hl).2⟩

theorem silent (hn : ¬∃ a, fires d c b a) (hx : inputSymbol x c.inputPos = b) :
    observed d x (t+1) c o ↔ o = [1] := by
  obtain ⟨h₁,h₂⟩ := idle hn hx
  have he : (stepOut d x)^[t] (stepOut d x (c,o)) = stepOut d x (c,o) :=
    Function.iterate_fixed (stepOut_of_state_eq_none (d:=d) (x:=x) h₁ (stepOut d x (c,o)).2) t
  rw [observed,Function.iterate_succ_apply,he]
  simp [stepOut,h₂,h₁]

theorem initial {x : List ℕ} (h : Accepts d x t) : ∃ a, fires d (init d) x.head? a := by
  obtain ⟨a,h₁,_,_,hh⟩ := starts h
  exact ⟨a,d.q₀,rfl,hh,h₁.2.2⟩
end QGCT.Fourth
