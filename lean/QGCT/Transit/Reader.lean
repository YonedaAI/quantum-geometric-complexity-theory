module

public import QGCT.First.Words
public import QGCT.Catalog.SATWords

/-!
# Cut reports for a bounded two-way reader with an external clock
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

/-- The transition is allowed to depend on the absolute position.
Only the state space will be finite. -/
structure Reader (Q : Type) where
  update : Q → ℕ → Option ℕ → Q × ℕ
  test : Q → Bool
  right : ∀ q p a, (update q p a).2 ≤ p+1
  left : ∀ q p a, p ≤ (update q p a).2+1

namespace Reader

variable (R : Reader Q)
def next (x : List ℕ) (q : Q) (p : ℕ) := R.update q p (inputSymbol x p)

def run (x : List ℕ) : ℕ → Q → ℕ → Bool
  | 0, q, _ => R.test q
  | t+1, q, p =>
    let u := R.next x q p
    R.test q || run x t u.1 u.2

/-- No event by expiry, or the first entrance to the right (new state)
or success on the left (no new state), with its delay. -/
abbrev Event (Q : Type) := Option (ℕ × Option Q)

def delay (e : Event Q) : Event Q := e.map fun a => (a.1+1,a.2)

def visit (x : List ℕ) : ℕ → Q → ℕ → Event Q
  | 0, q, p =>
    if x.length < p then some (0,some q)
    else if R.test q then some (0,none)
    else none
  | T+1, q, p =>
    if x.length < p then some (0,some q)
    else if R.test q then some (0,none)
    else
      let a := R.next x q p
      delay (visit x T a.1 a.2)

theorem due {e : Option Q} (h : R.visit x T q p = some (t,e)) : t ≤ T := by
  induction T generalizing t q p with
  | zero =>
    rw [visit] at h
    split at h <;> simp_all
  | succ T ih =>
    rw [visit] at h
    split at h
    · cases h; omega
    split at h
    · cases h; omega
    simp only [delay,Option.map_eq_some_iff] at h
    obtain ⟨⟨s,e'⟩,hu,he⟩ := h
    cases he
    exact Nat.succ_le_succ (ih hu)

theorem paid {r : Q} (hp : p ≤ x.length)
    (h : R.visit x T q p = some (t,some r)) : 0 < t := by
  cases T with
  | zero => simp [visit,Nat.not_lt.mpr hp] at h
  | succ T =>
    rw [visit,ite_eq_right (Nat.not_lt.mpr hp)] at h
    split at h
    · cases h
    simp only [delay,Option.map_eq_some_iff] at h
    obtain ⟨⟨s,e⟩,_,he⟩ := h
    cases he
    omega

theorem before (x y : List ℕ) (hp : p ≤ x.length) (q : Q) :
    R.next (x++y) q p = R.next x q p := by
  unfold next inputSymbol
  by_cases h : p = 0
  · simp [h]
  simp only [ite_eq_right h,List.head?_drop,List.getElem?_append_left (show p-1 < x.length by omega)]

theorem after (hx : x.length = y.length) (hp : x.length < p) :
    R.next (x++z) q p = R.next (y++z) q p := by
  have h : p ≠ 0 := by omega
  simp only [next,inputSymbol,ite_eq_right h,List.head?_drop,
    List.getElem?_append_right (show x.length ≤ p-1 by omega),
    List.getElem?_append_right (show y.length ≤ p-1 by omega),hx]

end Reader
end QGCT.Transit
