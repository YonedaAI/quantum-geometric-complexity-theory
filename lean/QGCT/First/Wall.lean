module

public import QGCT.First.Loop

/-!
# A one-way live transition prevents reading any earlier symbol again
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

def wall (p : ℕ) (c : SCfg) := p ≤ c.inputPos ∨ c.state = none

theorem stays {p s : ℕ} {d : Desc} (hu : Unique d s)
    {c : SCfg} (hc : wall p c) {x : List ℕ} (hx : inputSymbol x p = some s) :
    wall p (Universal.step d x c).1 := by
  rw [wall,Universal.step]
  split
  · exact hc
  next q hq =>
    have hp : p ≤ c.inputPos := hc.resolve_right (by simp [hq])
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
      | one => simp only [moveInput]; split <;> omega
      | neg_one =>
        suffices p ≠ c.inputPos by simp only [moveInput]; omega
        intro he
        obtain ⟨b,hb,honly⟩ := hu
        have heq : r = b := by
          refine honly r ⟨hm,?_,Or.inl hs⟩
          rw [hk,SCfg.key,←he,hx]
        rw [heq,hb.2.1] at h
        contradiction

theorem behind {p s : ℕ} {d : Desc} (hu : Unique d s)
    {x y : List ℕ} (hx : inputSymbol x p = some s)
    (hxy : ∀ i ≥ p, inputSymbol x i = inputSymbol y i)
    (t : ℕ) {c : SCfg} (hc : wall p c) (out : List ℕ) :
    (stepOut d x)^[t] (c,out) = (stepOut d y)^[t] (c,out) := by
  induction t generalizing c out with
  | zero => rfl
  | succ t ih =>
    have hs : stepOut d x (c,out) = stepOut d y (c,out) := by
      rcases hc with hp|hh
      · simp only [stepOut,step_eq_stepWith,hxy c.inputPos hp]
      rw [stepOut_of_state_eq_none hh,stepOut_of_state_eq_none hh]
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,←hs]
    exact ih (stays hu hc hx) _

theorem out_monotone {d : Desc} {x : List ℕ} (t : ℕ) (c : SCfg) (out : List ℕ) :
    out.length ≤ ((stepOut d x)^[t] (c,out)).2.length := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (by simp [stepOut])

theorem small_output {d : Desc} {x : List ℕ} {t p q : ℕ} {out : List ℕ}
    (h : From d x t p q out) : out.length ≤ 1 := by
  have he := congrArg (fun a => a.1.length) h
  exact (out_monotone t _ _).trans (le_of_eq he)
end QGCT.First
