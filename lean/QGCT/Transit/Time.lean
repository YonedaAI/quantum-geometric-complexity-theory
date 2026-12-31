module

public import QGCT.Transit.Cost

/-!
# An accepting trajectory can be shortened to visit each configuration once
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transit

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First
variable {Q : Type} {x y z : List ℕ} {p L T t : ℕ} {q : Q}
variable {d : Desc} {c : SCfg} {r : Entry}

namespace Reader
variable (R : Reader Q)

def advance (x : List ℕ) (a : Q × ℕ) := R.next x a.1 a.2
def liveAt (x : List ℕ) (a : Q × ℕ) (t : ℕ) :=
  R.test (((R.advance x)^[t] a).1) = true

theorem hit (x : List ℕ) (a : Q × ℕ) (t : ℕ) :
    R.run x t a.1 a.2 = true ↔ ∃ s ≤ t, R.liveAt x a s := by
  induction t generalizing a with
  | zero => simp [run,liveAt]
  | succ t ih =>
    simp only [run,Bool.or_eq_true,ih (R.next x a.1 a.2)]
    constructor
    · rintro (h|⟨s,hs,hh⟩)
      · exact ⟨0,Nat.zero_le _,h⟩
      exact ⟨s+1,Nat.succ_le_succ hs,by rw [liveAt,Function.iterate_succ_apply]; exact hh⟩
    rintro ⟨_|s,hs,hh⟩
    · exact .inl hh
    rw [liveAt,Function.iterate_succ_apply] at hh
    exact .inr ⟨s,Nat.le_of_succ_le_succ hs,hh⟩

def bounded (x : List ℕ) := ∀ q p, p ≤ x.length + 1 → (R.next x q p).2 ≤ x.length + 1

theorem steps (hx : R.bounded x) (hp : p ≤ x.length+1) (q : Q) (s : ℕ) :
    ((R.advance x)^[s] (q,p)).2 ≤ x.length+1 := by
  induction s with
  | zero => exact hp
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact hx _ _ ih

theorem new_state {a : Q × ℕ} (h : ∃ s, R.liveAt x a s) :
    Function.Injective (fun i : Fin (Nat.find h + 1) => (R.advance x)^[i.val] a) := by
  have hm := Nat.find_spec h
  have hh {i j : ℕ} (hi : i < j) (hj : j ≤ Nat.find h)
      (he : (R.advance x)^[i] a = (R.advance x)^[j] a) : False := by
    apply Nat.find_min h (show Nat.find h - j + i < Nat.find h by omega)
    rw [liveAt,Function.iterate_add_apply,he,←Function.iterate_add_apply,Nat.sub_add_cancel hj]
    exact hm
  intro i j he
  rcases lt_trichotomy i.val j.val with h'|h'|h'
  · exact False.elim (hh h' (by omega) he)
  · exact Fin.ext h'
  exact False.elim (hh h' (by omega) he.symm)

theorem shorten [Fintype Q] (hx : R.bounded x) (hp : p ≤ x.length+1)
    (hl : Fintype.card Q * (x.length+2) ≤ T) (h : R.run x t q p = true) :
    R.run x T q p = true := by
  obtain ⟨s,_,hs⟩ := (R.hit x (q,p) t).mp h
  have ha : ∃ s, R.liveAt x (q,p) s := ⟨s,hs⟩
  let S (j : Fin (Nat.find ha+1)) := (R.advance x)^[j.val] (q,p)
  let emb : Fin (Nat.find ha+1) → Q × Fin (x.length+2) :=
    fun i => ((S i).1,⟨(S i).2,Nat.lt_succ_of_le (R.steps hx hp q _)⟩)
  have hi : Function.Injective emb := by
    intro i j he
    exact R.new_state ha (congrArg (fun u : Q × Fin (x.length+2) => (u.1,u.2.val)) he)
  have hc := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_prod,Fintype.card_fin] at hc
  exact (R.hit x (q,p) T).mpr ⟨Nat.find ha,by omega,Nat.find_spec ha⟩

end Reader

theorem safe_clock (d : Desc) (x : List ℕ) : (reader d).bounded x := by
  intro q p hp
  change (update d q p (inputSymbol x p)).2 ≤ _
  unfold update
  split
  · exact hp
  · exact hp
  unfold react
  split
  · exact hp
  exact moveInput_le hp _
end QGCT.Transit
