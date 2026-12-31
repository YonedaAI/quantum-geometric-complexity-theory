module

public import QGCT.Joint.Compressed

/-!
# Joint costs forced by one monochromatic witness packing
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

theorem retained {h a : ℕ} {e : ℝ}
    (hr : 2^h ≤ r) (hs : 1 ≤ (1-e) * (2:ℝ)^a) :
    (h:ℝ) - a ≤ bits (demand e r) := by
  by_cases ha : a ≤ h
  · have hpos : 0 < 1-e :=
      pos_of_mul_pos_left (zero_lt_one.trans_le hs) (by positivity)
    have hb : 2^(h-a) ≤ demand e r := by
      have hl : (2:ℝ)^(h-a) ≤ (demand e r:ℝ) := by
        calc
          _ ≤ (1-e)*2^a*2^(h-a) := le_mul_of_one_le_left (by positivity) hs
          _ = (1-e)*2^h := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le ha]
          _ ≤ (1-e)*r := mul_le_mul_of_nonneg_left (by exact_mod_cast hr) hpos.le
          _ ≤ _ := Nat.ceil_le.mp (le_max_right _ _)
      exact_mod_cast hl
    simpa only [bits_pow,bits_two,mul_one,Nat.cast_sub ha] using
      bits_mono (by positivity) hb
  exact le_trans (sub_nonpos.mpr (by exact_mod_cast (Nat.lt_of_not_ge ha).le)) (bits_nonneg _)

/-- All conclusions are imposed on the same color. A loss of a bits in
the bound corresponds to retaining a fraction of at least 2^(-a). -/
structure Pressure (v : Place k) (x y : D) (f : Word → Bool) (n : ℕ) (b : Bool) (h : ℕ) : Prop where
  identity : HasIdentity k p v f n b
  sectors : 2^h ≤ width f n b
  queries : ∀ (Z : Type) [Fintype Z] (Q : Sight.Process (BitString n) Z),
    Relay.Accurate f b Q → 2^h ≤ 36*Q.steps^2
  charges : ∀ (a : ℕ) (e : ℝ), 0 ≤ e → 1 ≤ (1-e) * (2:ℝ)^a →
    ∀ q ∈ costs k p v x y f n b e, dist x y * (h-a:ℝ) ≤ q

theorem pressure (hv : Odd (degree v)) {h : ℕ} (C : Relay.Cloud f n (2^h)) :
    Pressure k p v x y f n (f C.base) h where
  identity := (dark_iff k p hv).mp (dark_cloud C)
  sectors := cloud_width C
  queries _ _ Q hQ := C.energy Q hQ
  charges _ _ he ha _ hq :=
    (mul_le_mul_of_nonneg_left (retained (cloud_width C) ha) dist_nonneg).trans
      ((approximate k p hv he x y f n (f C.base)).2 hq)
end QGCT.Joint
