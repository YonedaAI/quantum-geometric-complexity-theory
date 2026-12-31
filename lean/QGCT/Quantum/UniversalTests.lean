module

public import QGCT.Quantum.UniversalTransfer

/-!
# The singleton and full residual variation tests are preserved
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {n m k l d s : ℕ}
    {p : Program signature n k} {q : Program signature n l}
    {r : Program signature n m}
    {X Y Z : Type}

open QGCT.Quantum.Echo

variable {C : Circuit signature n 1} {x y : BitString n}
    {A : Finset (Site C)} {a b : Site C}

open QGCT.Quantum.Nonlinear

variable {D : Circuit signature n 1} {J : Type} {f : BooleanFunction n} {T : Test f J}

open QGCT.Quantum.Counter

lemma Equivalent.tested {C D : Circuit signature (m*m) 1} (h : Equivalent C D)
    {G : Grid m} (ht : Tested C G) : Tested D G := by
  have e : answer D = answer C := funext h
  unfold Tested
  rw [e]
  exact ht

lemma Extends.resistant {C D : Circuit signature (m*m) 1} (h : Extends C.program D.program)
    {G : Grid m} (ht : Resistant C G) : Resistant D G := by
  obtain ⟨e,hg⟩ := h.tracks
  intro Advice Z _ _ b θ z hd he hh
  let u := fun x i => z x (e i)
  have hc : Describes (G.test.signals C) θ u := by
    intro x y hθ i hu
    have hi := hd x y hθ (e i) hu
    unfold Test.signals at hi
    rw [hg.signal] at hi
    exact hi
  apply (ht θ u hc he hh).trans
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (sum_le_sum_of_subset (subset_univ (univ.image e)))
  rw [sum_image e.injective.injOn]
  exact le_rfl


end QGCT.Quantum.Universal
