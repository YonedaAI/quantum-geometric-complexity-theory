module

public import QGCT.Joint.Margin

/-!
# Separation by approximate geometric reconstruction and both failure thresholds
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

theorem prerequisites (he : ∀ n, 0 ≤ ε n) (h : Diverges k p v x y ε) :
    Odd (degree v) ∧ 0 < dist x y ∧ P encBits ≠ NP encBits := by
  obtain ⟨n,_,b,_,hq⟩ := h (fun _ => false) (ComputableInPolyTime.const _) 0 0
  have hv : Odd (degree v) := by
    rcases Nat.even_or_odd (degree v) with h'|h'
    · simpa using hq 0 (free_even k p h' (he n) _ _ _ _ _).1
    exact h'
  refine ⟨hv,?_,?_⟩
  · by_contra! hh
    have hz := le_antisymm hh dist_nonneg
    have hp := (approximate k p hv (he n) x y (fun _ => false) n b).1
    simpa only [hz,zero_mul,lt_self_iff_false] using hq _ hp
  intro hh
  obtain ⟨f,hf,hz⟩ := vanishes (x:=x) (y:=y) k p hv he hh
  obtain ⟨m,_,a,ha,hq'⟩ := h f hf 0 0
  simpa using hq' 0 (hz m a ha).1

theorem robust (he : ∀ n, 0 ≤ ε n) (hb : Visible ε) :
    Diverges k p v x y ε ↔
      Odd (degree v) ∧ 0 < dist x y ∧ P encBits ≠ NP encBits :=
  ⟨prerequisites k p he,fun ⟨hv,hd,h⟩ => grows k p hv hd he hb h⟩

theorem constant_rate {e : ℝ} (h : e < 1) : Visible (fun _ => e) := by
  obtain ⟨c,hc⟩ := exists_nat_gt (1/(1-e))
  refine ⟨c,0,0,fun _ _ => ?_⟩
  rw [pow_zero,mul_one,mul_comm]
  exact ((div_lt_iff₀ (sub_pos.mpr h)).mp hc).le

/-- The full statement has no promises on distance, place parity or
magnitude of the nonnegative distortion. -/
theorem sharp {e : ℝ} (he : 0 ≤ e) :
    Diverges k p v x y (fun _ => e) ↔
      Odd (degree v) ∧ 0 < dist x y ∧ P encBits ≠ NP encBits ∧ e < 1 := by
  constructor
  · intro h
    obtain ⟨hv,hd,hh⟩ := prerequisites k p (fun _ => he) h
    refine ⟨hv,hd,hh,?_⟩
    by_contra! hn
    obtain ⟨n,_,b,_,hq⟩ := h (fun _ => false) (ComputableInPolyTime.const _) 0 0
    simpa using hq 0 (free_erasure k p v hn _ _ _ _ _).1
  rintro ⟨hv,hd,hh,ht⟩
  exact grows k p hv hd (fun _ => he) (constant_rate ht) hh

theorem cheap (hv : Odd (degree v)) (hd : 0 < dist x y)
    (he : ∀ n, 0 ≤ ε n) (hb : Visible ε) :
    P encBits = NP encBits ↔
    ∃ f, ComputableInPolyTime f encBits encBool ∧
      ∀ n b, HasIdentity k p v f n b → IsLeast (costs k p v x y f n b (ε n)) 0 := by
  refine ⟨vanishes k p hv he,?_⟩
  rintro ⟨f,hf,hz⟩
  by_contra hh
  obtain ⟨n,_,b,hb',hq⟩ := grows k p hv hd he hb hh f hf 0 0
  simpa using hq 0 (hz n b hb').1
end QGCT.Joint
