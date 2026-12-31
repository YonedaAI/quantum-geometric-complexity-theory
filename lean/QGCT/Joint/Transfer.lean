module

public import QGCT.Joint.Prices

/-!
# Uniform separation as a diverging geometric cost of recovering arithmetic operators
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Joint

open Cslib Cslib.Encoding Cslib.Complexity QGCT.Prefix
open QGCT.Deletion (Word)
open Turing.MultiTapeTM QGCT.Holography
open QGCT.Langlands.Arithmetic Matrix
variable {n r : ℕ} {f : Word → Bool} {b : Bool}

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
variable {A E : Type*} [Fintype A] [Fintype E] {V : E → Matrix A (Sector f n b) ℂ}
open TensorPricing
variable {D : Type*} [PseudoMetricSpace D] {x y : D}

def HasIdentity (P : Place k) (f : Word → Bool) (n : ℕ) (b : Bool) :=
  ∃ u : BitString n, f (List.ofFn u) = b ∧ atPlace k p P (phase f n b u) = 1

/-- On the equality side a *single* bit of preprocessing leaves only one
simple constituent on every class containing an identity input. -/
theorem free_of_equality (he : P encBits = NP encBits)
    {P : Place k} (hP : Odd (degree P)) :
    ∃ f, ComputableInPolyTime f encBits encBool ∧
      ∀ n b, HasIdentity k p P f n b → IsLeast (prices k p P x y f n b) 0 := by
  have hp : sat.language ∈ Cslib.Complexity.P encBits := by rw [he]; exact sat.in_NP
  obtain ⟨f,hf,hh⟩ := mem_P.mp hp
  refine ⟨f,hf,fun n b h => ?_⟩
  have ho := one_of_correct hh ((dark_iff k p hP).mpr h)
  simpa only [ho,bits_one,mul_zero] using minimum k p hP x y f n b

/-- The comparison threshold is logarithmic in *input length*. No
assumption on the number, dimensions or placement of internal tensors. -/
theorem transfer {v : Place k} (hv : Odd (degree v)) (hd : 0 < dist x y) :
    P encBits ≠ NP encBits ↔
      ∀ f, ComputableInPolyTime f encBits encBool → ∀ d N : ℕ,
      ∃ n ≥ N, ∃ b, HasIdentity k p v f n b ∧
        ∀ q ∈ prices k p v x y f n b, dist x y * (d * bits (n+1)) < q := by
  constructor
  · intro h f hf d N
    obtain ⟨n,hn,b,hh,hw⟩ := large h hf 1 d N
    rw [one_mul] at hw
    exact ⟨n,hn,b,(dark_iff k p hv).mp hh,(high_price k p hv hd d).mp hw⟩
  intro h he
  obtain ⟨f,hf,hh⟩ := free_of_equality (x:=x) (y:=y) k p he hv
  obtain ⟨n,_,b,hb,hq⟩ := h f hf 0 0
  simpa using hq 0 (hh n b hb).1

theorem equality {v : Place k} (hv : Odd (degree v)) (hd : 0 < dist x y) :
    P encBits = NP encBits ↔ ∃ f, ComputableInPolyTime f encBits encBool ∧
      ∀ n b, HasIdentity k p v f n b → IsLeast (prices k p v x y f n b) 0 := by
  refine ⟨fun he => free_of_equality k p he hv,?_⟩
  rintro ⟨f,hf,hh⟩
  by_contra h
  obtain ⟨n,_,b,hb,hq⟩ := (transfer k p hv hd).mp h f hf 0 0
  simpa using hq 0 (hh n b hb).1
end QGCT.Joint
