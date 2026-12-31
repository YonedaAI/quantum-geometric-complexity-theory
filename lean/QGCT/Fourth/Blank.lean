module

public import QGCT.Fourth.Run

/-!
# The forced blank transition emits once and cannot return immediately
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

theorem limit (h : observed d x t c o) : o.length ≤ 1 := by
  induction t generalizing c o with
  | zero =>
    have he : o = [1] := congrArg Prod.fst h
    rw [he]; rfl
  | succ t ih =>
    rw [observed,Function.iterate_succ_apply] at h
    have hs := ih (o:=(stepOut d x (c,o)).2) (c:=(stepOut d x (c,o)).1) h
    simp only [stepOut,List.length_append] at hs
    omega

theorem fires.deterministic (ha : fires d c b a) (he : fires d c b e) : a = e := by
  obtain ⟨q,hq,h,_⟩ := ha
  obtain ⟨s,hs,h',_⟩ := he
  obtain rfl := Option.some.inj (hq.symm.trans hs)
  exact Option.some.inj (h.symm.trans h')

theorem blank_origin (hd : Narrow d) (ha : fires d (init d) none a)
    (he : fires d c none e) (hc : adequate d c) : fresh d c :=
  he.place ha (hd.blank _ _ (he.takes hc) (ha.takes (complete _)))

theorem empty_at (p : ℕ) : inputSymbol [] p = none := by simp [inputSymbol]

theorem must_emit (hd : Narrow d) (ha : fires d (init d) none a)
    (hc : adequate d c) (hs : observed d [] t c []) : a.2.output = some 1 := by
  induction t generalizing c with
  | zero => cases hs
  | succ t ih =>
    by_cases he : ∃ e, fires d c none e
    · obtain ⟨e,he⟩ := he
      have hu := ha.again (blank_origin hd ha he hc)
      have hh := (hu.next (empty_at _)).mp hs
      cases ho : a.2.output with
      | none =>
        rw [ho] at hh
        exact ho.symm.trans (ih (correct_width hc none a) hh)
      | some j =>
        have hw : ∀ t c o, observed d [] t c (j::o) → j = 1 := by
          intro n
          induction n with
          | zero =>
            intro c o h
            exact (List.cons.inj (show j::o = [1] from congrArg Prod.fst h)).1
          | succ n hi =>
            intro c o h
            rw [observed,Function.iterate_succ_apply] at h
            exact hi (Universal.step d [] c).1 (o ++ (Universal.step d [] c).2.toList) h
        rw [ho] at hh
        exact congrArg some (hw _ _ [] hh)
    have hn := (silent he (empty_at _)).mp hs
    contradiction

theorem no_return (hd : Narrow d) (ha : fires d (init d) none a)
    (hs : Accepts d [] (t+2)) :
    a.2.output = some 1 ∧ ¬fresh d (runAct (init d) none a) := by
  have ho := must_emit hd ha (complete _) (t:=t+2) hs
  refine ⟨ho,fun hf => ?_⟩
  have h₁ := (ha.next (o:=[]) (t:=t+1) (empty_at _)).mp hs
  have h₂ := ((ha.again hf).next (empty_at _)).mp h₁
  have := limit h₂
  simp [ho] at this
end QGCT.Fourth
