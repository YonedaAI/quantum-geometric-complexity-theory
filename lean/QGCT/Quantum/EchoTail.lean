module

public import QGCT.Quantum.EchoScale

/-!
# A linear population of distinct gates above any fixed sensitivity
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Token

variable {m r t h : ℕ} {C : Circuit signature (m*m) 1}

open scoped Classical



def radius (k d : ℕ) := 88*(1+3*d*k)

def factor (k d : ℕ) := 88*Venue.palette 6 (radius k d)

lemma factor_pos (k d : ℕ) : 0 < factor k d := by
  unfold factor Venue.palette
  exact Nat.mul_pos (by decide) (Nat.succ_pos _)

namespace Distant

variable (D : Distant C r) {Advice Symbol : Type}
    {θ : (Labels m → Bool) → Advice} {d k : ℕ}

private lemma tail_bound {n g b k d : ℕ} (hg : g ≤ k*n)
    (ht : radius k d*n ≤ 44*(Venue.palette 6 (radius k d)*(radius k d*b) + n + 3*d*g)) :
    n ≤ factor k d*b := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < radius k d by unfold radius; omega)
  have h : radius k d*n = 88*(n+3*d*(k*n)) := by unfold radius;ring
  unfold factor
  linarith only [ht,h,Nat.mul_le_mul_left (3*d) hg]

/-- A linear circuit has a linear population of distinct hard gates after
any sublinear shared advice. The constants depend on the size and
sensitivity thresholds only. -/
theorem density [Fintype Advice]
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ht : radius k d ≤ r) (hd : 1 ≤ d) (hg : C.size ≤ k*(m*m))
    (he : Fintype.card Advice ≤ 2^h) (θ : (Labels m → Bool) → Advice) :
    m*m ≤ factor k d*(h+(D.test.hard C θ d).card) :=
  tail_bound hg (D.bound hc ht hd he θ)

theorem tail [Fintype Advice]
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ht : radius k d ≤ r) (hd : 1 ≤ d) (hg : C.size ≤ k*(m*m))
    (he : Fintype.card Advice ≤ 2^h) (ha : 2*factor k d*h ≤ m*m)
    (θ : (Labels m → Bool) → Advice) :
    m*m ≤ 2*factor k d*(D.test.hard C θ d).card := by
  have h₁ := D.density hc ht hd hg he θ
  rw [mul_add] at h₁
  rw [mul_assoc] at ha ⊢
  omega

end Distant

end QGCT.Quantum.Echo
