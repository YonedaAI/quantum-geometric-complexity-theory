module

public import QGCT.Transit.Reader

/-!
# An exact first-exit formula for every smaller time allowance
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

namespace Reader
variable (R : Reader Q)

def resolve (w : List ℕ) (L t : ℕ) : Event Q → Bool
  | none => false
  | some (s,none) => decide (s ≤ t)
  | some (s,some a) => if s ≤ t then R.run w (t-s) a (L+1) else false

theorem late (w : List ℕ) (L : ℕ) (e : Event Q) :
    R.resolve w L 0 (delay e) = false := by
  rcases e with _|⟨_,_|_⟩ <;> simp [resolve,delay]

theorem decrement (w : List ℕ) (L t : ℕ) (e : Event Q) :
    R.resolve w L (t+1) (delay e) = R.resolve w L t e := by
  rcases e with _|⟨_,_|_⟩ <;> simp [resolve,delay]

theorem stop (h : R.test q = true) (w : List ℕ) (p t : ℕ) :
    R.run w t q p = true := by cases t <;> simp [run,h]

theorem exit (x z : List ℕ) (T t : ℕ) (ht : t ≤ T) (q : Q) (p : ℕ)
    (hp : p ≤ x.length+1) :
    R.run (x++z) t q p = R.resolve (x++z) x.length t (R.visit x T q p) := by
  induction T generalizing t p q with
  | zero =>
    obtain rfl : t = 0 := by omega
    rw [visit]
    split
    · obtain rfl : p = x.length+1 := by omega
      simp [resolve]
    simp [run,resolve]
    cases R.test q <;> simp
  | succ T ih =>
    rw [visit]
    split
    · obtain rfl : p = x.length+1 := by omega
      simp [resolve]
    rename_i hn
    have hl : p ≤ x.length := Nat.le_of_not_gt hn
    split
    · rename_i h
      rw [R.stop h]
      simp [resolve]
    rename_i hh
    have hf := Bool.eq_false_iff.mpr hh
    cases t with
    | zero => simp only [run,hf,late]
    | succ t =>
      simp only [run,hf,Bool.false_or,R.before x z hl,decrement]
      exact ih _ (by omega) _ _ ((R.right _ _ _).trans (Nat.succ_le_succ hl))

end Reader
end QGCT.Transit
