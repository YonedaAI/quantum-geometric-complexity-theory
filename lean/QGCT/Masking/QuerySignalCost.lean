module

public import QGCT.Masking.QuerySignalAddress

/-!
# Joint bounds for every powered arithmetic entry, transcript and coherent effect
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

open Cycles (Policy row outcomes)

theorem effect_edits {E : Experiment n t} (h : Cycles.AcceptanceBudget E v)
    (f g : BooleanFunction n) (c : ℕ) :
    |Cycles.observed E f c - Cycles.observed E g c|/(2^n)^c ≤
      4*c*t*v*Noise.edits f g/2^n := by
  let δ := (2:ℝ)*c*(2*t)*Noise.edits f g/2^n
  have hh : ∀ d≤2*t, Cycles.Close f g c d (δ * (2^n)^c) := by
    intro d hd xs
    apply (div_le_iff₀ (by positivity : 0<((2:ℝ)^n)^c)).mp
    apply (entry_edits f g xs c).trans
    unfold δ
    have he : (d:ℝ)≤2*t := by exact_mod_cast hd
    gcongr
  rw [div_le_iff₀ (by positivity)]
  apply (h.control (by unfold δ; positivity) hh).trans
  unfold δ
  exact le_of_eq (by ring)

/-- All powers, orders, policies and effects fitting the respective budgets. -/
structure Tested (x ε : ℝ) (f g : BooleanFunction n) : Prop where
  entry : ∀ c d : ℕ, (2:ℝ)*c*d ≤ x → ∀ xs : Fin d → BitString n,
    |moment f xs ^ c - moment g xs ^ c| / (2^n)^c ≤ ε
  policy : ∀ (c d : ℕ) (P : Policy n d), c*(#(footprint P):ℝ) ≤ x → P.tv f g c ≤ ε
  effect : ∀ (c t : ℕ) (E : Experiment n t) (L : ℝ), Cycles.AcceptanceBudget E L →
    4*c*t*L ≤ x → |Cycles.observed E f c - Cycles.observed E g c|/(2^n)^c ≤ ε

theorem tested_of_edits {x : ℝ} (h : x*Noise.edits f g / 2^n ≤ ε) : Tested x ε f g := by
  have hh {v : ℝ} (hv : v≤x) : v*Noise.edits f g / 2^n ≤ ε :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity))
      (by positivity)).trans h
  exact ⟨fun _ _ he xs => (entry_edits f g xs _).trans (hh he),
    fun _ _ P he => (policy_edits P f g _).trans (hh he),
    fun _ _ _ _ hu he => (effect_edits hu f g _).trans (hh he)⟩

theorem Tested.fixed {x : ℝ} (h : Tested x ε f g) (hc : c*(d:ℝ) ≤ x) :
    Cycles.Fixed f g c d ε := by
  intro i hi xs
  apply h.policy
  have he := (fixed_footprint xs).trans hi
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by positivity)).trans hc

theorem Tested.adaptive {x : ℝ} (h : Tested x ε f g) (hc : c*((2:ℝ)^d*d) ≤ x) :
    Cycles.Adaptive f g c d ε := by
  intro i hi P
  apply h.policy
  apply le_trans _ hc
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (footprint_size P).trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0<2) hi) hi)

theorem Tested.physical {x : ℝ} (h : Tested x ε f g)
    (hz : 0≤z) (hc : 4*c*t*(L*(2*z)^t)^2 ≤ x) :
    Cycles.Outcomes (Mixed.physical L z n t c) f g c ε :=
  fun E he => h.effect c t E _ (Cycles.GateCap.bound he hz) hc

end Coherent.Quotients.Fusion

end QGCT.Masking
