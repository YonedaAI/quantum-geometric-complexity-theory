module

public import QGCT.Quantum.EchoSum
public import QGCT.Quantum.EchoFar

/-!
# Size, shared information, and residual sensitivity
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Token

variable {m r t h : ℕ} {C : Circuit signature (m*m) 1}

open scoped Classical


lemma volume_eq (J : Type) [Fintype J] : volume J = 2^Fintype.card J := by
  simp [volume]

lemma volume_pos (J : Type) [Fintype J] : 0 < volume J := Fintype.card_pos

namespace Distant

variable (D : Distant C r) {Advice Symbol : Type}
    {θ : (Labels m → Bool) → Advice} {d k : ℕ}

lemma clean : Clean D.test := paired_clean D.labeling D.σ D.cyclic

private lemma arithmetic_bound {U t n P h B g d : ℕ} (hu : 0 < U)
    (hl : t*n*U ≤ 44*(P*(t*(h*U)) + B)) (hb : B ≤ n*U + 3*g*(d*U)) :
    t*n ≤ 44*(P*(t*h) + n + 3*d*g) := by
  apply Nat.le_of_mul_le_mul_right _ hu
  linarith only [hl,hb]

/-- On one fixed rejecting family all radii and all dictionaries are allowed.
Hard gates are counted once even when they have arbitrarily many consumers. -/
theorem bound [Fintype Advice]
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (ht : t ≤ r) (hd : 1 ≤ d) (he : Fintype.card Advice ≤ 2^h) (θ : (Labels m → Bool) → Advice) :
    t*(m*m) ≤ 44*(Venue.palette 6 t*(t*(h+(D.test.hard C θ d).card)) + m*m + 3*d*C.size) := by
  obtain ⟨R,h₁,h₂,h₃⟩ := D.test.encode C θ d D.clean
  have hs := occurrence_bound C R hd h₁ h₂
  have hl := D.load hc ht h₃ (D.test.enlarged_card C θ d he)
  exact arithmetic_bound (volume_pos _) hl hs

end Distant

end QGCT.Quantum.Echo
