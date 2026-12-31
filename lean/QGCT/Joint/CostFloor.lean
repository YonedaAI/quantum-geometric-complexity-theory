module

public import QGCT.Joint.Obstruction
public import QGCT.Consistency.FullInput
public import QGCT.Cycles.SatCloudExact

/-!
# Unconditional resistance at every large length under classical resource bounds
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
open Consistency.Locks (quota full_cloud)
open Cycles.CloudGeometry

/-- For arbitrary, possibly nonuniform functions on the full binary input. -/
theorem sequential (hv : Odd (degree v)) (hn : 2304 ≤ n)
    (hf : 128 * Catalog.Split.price {w | f w = true} n < n^2) :
    ∃ b, Pressure k p v x y f n b (quota n - 1) := by
  obtain ⟨C⟩ := full_cloud hn hf
  exact ⟨_,pressure k p hv C⟩

theorem via_support (hv : Odd (degree v)) (hn : 380 ≤ n) (hs : 1 ≤ slots n)
    {A : Type*} [Ring A] {m : ℕ} (hf : Supported A n m f) (hm : m < n/2) :
    ∃ b, Pressure k p v x y f n b (slots n - 1) := by
  obtain ⟨C⟩ := (hf.reflects hm).packed hn hs
  exact ⟨_,pressure k p hv C⟩

theorem via_scores (hv : Odd (degree v)) {m : ℕ}
    (hn : 8*Catalog.Split.Parity.factor n ≤ n)
    (hf : Threshold f n m) (hm : m+2 ≤ 2*Catalog.Split.Parity.size n) :
    ∃ b, Pressure k p v x y f n b (2*Catalog.Split.Parity.size n-m-2) := by
  obtain ⟨B⟩ := hf.at_size hn hm
  exact ⟨_,pressure k p hv (B.cloud (by positivity))⟩
end QGCT.Joint
