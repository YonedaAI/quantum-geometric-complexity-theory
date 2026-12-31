module

public import QGCT.Joint.Approximate

/-!
# Allowing the signal to shrink at any inverse polynomial rate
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
open Resilience
variable {D : Type*} [PseudoMetricSpace D] {x y : D}
  {ε : ℕ → ℝ} {v : Place k}

def Diverges (v : Place k) (x y : D) (ε : ℕ → ℝ) : Prop :=
  ∀ f, ComputableInPolyTime f encBits encBool → ∀ d N : ℕ,
    ∃ n ≥ N, ∃ b, HasIdentity k p v f n b ∧
      ∀ q ∈ costs k p v x y f n b (ε n), dist x y * (d * bits (n+1)) < q

def Visible (ε : ℕ → ℝ) :=
  ∃ c t m : ℕ, ∀ n ≥ m, 1 ≤ (1-ε n) * (c * (n+1:ℝ)^t)

theorem expands {c t d w : ℕ} {e : ℝ} (hp :
    1 ≤ (1-e) * (c * (n+1:ℝ)^t)) (hw : c*(n+1)^(t+d) < w) :
    (n+1)^d < demand e w := by
  have h : 0 < 1-e := pos_of_mul_pos_left (zero_lt_one.trans_le hp) (by positivity)
  have ht : (c:ℝ)*(n+1:ℝ)^(t+d) < w := by exact_mod_cast hw
  have hn : ((n+1:ℕ)^d : ℝ) < (demand e w:ℝ) := by
    push_cast
    calc
      _ ≤ (1-e) * (c * (n+1:ℝ)^t) * (n+1:ℝ)^d :=
        le_mul_of_one_le_left (by positivity) hp
      _ = (1-e) * (c * (n+1:ℝ)^(t+d)) := by rw [pow_add]; ring
      _ < (1-e) * w := mul_lt_mul_of_pos_left ht h
      _ ≤ _ := Nat.ceil_le.mp (le_max_right _ _)
  exact_mod_cast hn

theorem grows (hv : Odd (degree v)) (hd : 0 < dist x y)
    (he : ∀ n, 0 ≤ ε n) (hb : Visible ε) (h : P encBits ≠ NP encBits) :
    Diverges k p v x y ε := by
  intro f hf d N
  obtain ⟨c,t,m,hy⟩ := hb
  obtain ⟨n,hn,b,hh,hw⟩ := large h hf c (t+d) (max m N)
  have hs := expands (hy n (le_trans (le_max_left _ _) hn)) hw
  refine ⟨n,le_trans (le_max_right _ _) hn,b,(dark_iff k p hv).mp hh,fun q hq => ?_⟩
  rw [←bits_pow]
  exact (mul_lt_mul_of_pos_left (strict_bits (by positivity) hs) hd).trans_le
    ((approximate k p hv (he n) x y f n b).2 hq)

theorem vanishes (hv : Odd (degree v)) (he : ∀ n, 0 ≤ ε n)
    (h : P encBits = NP encBits) :
    ∃ f, ComputableInPolyTime f encBits encBool ∧
      ∀ n b, HasIdentity k p v f n b → IsLeast (costs k p v x y f n b (ε n)) 0 := by
  have hp : sat.language ∈ P encBits := by rw [h]; exact sat.in_NP
  obtain ⟨f,hf,hh⟩ := mem_P.mp hp
  refine ⟨f,hf,fun n b hb => ?_⟩
  have ho := one_of_correct hh ((dark_iff k p hv).mpr hb)
  simpa only [ho,Resilience.single (he n),bits_one,mul_zero] using
    approximate k p hv (he n) x y f n b
end QGCT.Joint
