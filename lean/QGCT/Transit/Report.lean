module

public import QGCT.Transit.Resume

/-!
# A finite report independent of the suffix and every recrossing time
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

abbrev Ticket (Q : Type) (T : ℕ) := Option (Fin (T+1) × Option Q)
abbrev Report (Q : Type) (T : ℕ) := Bool → Q → Ticket Q T

def box (T : ℕ) (e : Event Q) : Ticket Q T :=
  e.map fun a => (⟨min a.1 T,by omega⟩,a.2)
def unbox (e : Ticket Q T) : Event Q := e.map fun a => (a.1.val,a.2)

theorem exact_ticket (x : List ℕ) (T : ℕ) (q : Q) (p : ℕ) :
    unbox (box T (R.visit x T q p)) = R.visit x T q p := by
  rcases h : R.visit x T q p with _|⟨t,e⟩
  · rfl
  simp [box,unbox,min_eq_left (R.due h)]

def report (T : ℕ) (x : List ℕ) : Report Q T :=
  fun b q => box T (R.visit x T q (if b then 1 else x.length))

theorem agrees (hx : x.length = y.length) (he : R.report T x = R.report T y)
    (hp : p = 1 ∨ p = x.length) (q : Q) :
    R.visit x T q p = R.visit y T q p := by
  have ht (b : Bool) := congrArg unbox (congrFun (congrFun he b) q)
  simp only [report,exact_ticket] at ht
  rcases hp with rfl|rfl
  · exact ht true
  rw [hx]
  simpa [hx] using ht false

theorem suffix (hx : x.length = y.length) (he : R.report T x = R.report T y)
    (z : List ℕ) (t : ℕ) (ht : t ≤ T) (q : Q) (p : ℕ) (hp : p = 1 ∨ x.length ≤ p) :
    R.run (x++z) t q p = R.run (y++z) t q p := by
  induction t using Nat.strong_induction_on generalizing q p with
  | ind t ih =>
    by_cases hb : p ≤ x.length
    · have eq := R.agrees hx he (by omega : p = 1 ∨ p = x.length) q
      rw [R.exit x z T _ ht _ _ (by omega), R.exit y z T _ ht _ _ (by omega),←hx,←eq]
      rcases hv : R.visit x T q p with _|⟨s,_|a⟩
      · rfl
      · rfl
      have hs := R.paid hb hv
      simp only [resolve]
      split
      · exact ih _ (by omega) (by omega) a _ (by omega)
      rfl
    cases t with
    | zero => rfl
    | succ t =>
      have ha := R.after (z:=z) (q:=q) hx (Nat.lt_of_not_ge hb)
      have hu := R.left q p (inputSymbol (y++z) p)
      change p ≤ (R.next (y++z) q p).2+1 at hu
      simp only [run,ha]
      exact congrArg (R.test q || ·) (ih t (by omega) (by omega) _ _ (by omega))

theorem messages [Fintype Q] (T : ℕ) : Fintype.card (Report Q T) =
    ((T+1)*(Fintype.card Q + 1) + 1)^(Fintype.card Q * 2) := by
  simp [Report,Ticket,←pow_mul]
end Reader
end QGCT.Transit
