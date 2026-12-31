module

public import QGCT.Relay.Cost
public import QGCT.First.Words

/-!
# Both truth values at each sufficiently large exact input length
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Relay

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Quantum
open QGCT.Deletion
variable {n : ℕ}

@[simp] theorem blank_length (m : ℕ) : (blank m).length = m := List.length_replicate ..

theorem blank_no {m : ℕ} (hm : 1 ≤ m) : blank m ∉ sat.language := by
  cases m with
  | zero => omega
  | succ m =>
    rw [semantics,blank,List.replicate_succ,parse,First.frames_cons,List.map_cons]
    rintro ⟨τ,h⟩
    simp only [clause,undelimit,frames_nil,List.map_nil] at h
    exact Bool.false_ne_true (List.all_eq_true.mp h [] List.mem_cons_self)

theorem discard_true (m : ℕ) : dropDelimited (List.replicate m true) = [] := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m ih _ => rw [List.replicate_succ,List.replicate_succ]; exact ih

theorem positive {m : ℕ} (hm : 2 ≤ m) : ∃ w : Word, w.length = m ∧ w ∈ sat.language := by
  refine ⟨true :: false :: List.replicate (m-2) true,by simp; omega,?_⟩
  rw [semantics,parse,First.frames_cons]
  simp only [undelimit,dropDelimited,discard_true,frames_nil,List.map_cons,List.map_nil]
  refine ⟨fun _ => false,?_⟩
  simp only [clause,First.frames_cons,undelimit,List.map_cons]
  rfl

theorem tag_at {m : ℕ} (hm : 1 ≤ m) :
    (tag (blank m) 0).length = width m ∧ tag (blank m) 0 ∉ sat.language :=
  ⟨by rw [tag_length,blank_length],mt (tag_sat ..).mp (blank_no hm)⟩
end QGCT.Relay
