module

public import QGCT.Moments.Unified

/-!
# The tensor and Euler criteria

Fix any admissible sites, field of tensor coefficients and constant
field data. One can use the same arithmetic place at every input length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits.Boolean
open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic QGCT.TensorPricing
open scoped PowerSeries.WithPiTopology

namespace QGCT.Moments

variable {E : Type*} [PseudoMetricSpace E] (A : Sites E) (K : Type*) [Field K]

def layoutTest : Test := fun n m k D _ H =>
  ∃ t, ∀ g, H g → A.fits K (D.level g k) (Probe.cutoff n m k) t

theorem valid_layout : Valid (layoutTest A K) :=
  Valid.of_public fun hm f z H => pass_layouts H (labelled f z) A K hm

theorem layout_criterion :
    (¬ NP encBits ⊆ PPolyOn encBits) ↔ ∃ D : Description,
      ordinary (layoutTest A K) D.language.slice := Valid.np_transfer (valid_layout A K)

variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {e : ℕ} [NeZero e] {G : Subgroup (Gal(Extension F p e / F))}
    [Fintype (Gal(Extension F p e / F) ⧸ G)] [DecidableEq (Gal(Extension F p e / F) ⧸ G)]
    (h : 2 ∣ Nat.card G) (s : CosetSection G)

def eulerTest : Test := fun _ m k D _ H => ∀ g, H g →
    -2*(coeff 1 (∏' Q : Place F,
      (probeFactor h s (D.evenFlag g k) Q)⁻¹)).re < (Nat.card F:ℝ)*m^(2*k)

def placeTest (Q : Place F) : Test := fun _ m k D _ H => ∀ g, H g →
    (2:ℝ)^Nat.gcd G.index (degree Q) *
      ‖coeff (degree Q) (probeFactor h s (D.evenFlag g k) Q)‖ <
    ((m:ℝ)^(2*k))^Nat.gcd G.index (degree Q)

theorem valid_euler : Valid (eulerTest h s) :=
  Valid.of_public fun _ f z H => pass_euler H (labelled f z) h s

theorem valid_place (Q : Place F) (hq : Odd (degree Q / Nat.gcd G.index (degree Q))) :
    Valid (placeTest h s Q) :=
  Valid.of_public fun _ f z H => pass_place H (labelled f z) h s Q hq

theorem euler_criterion :
    (¬ NP encBits ⊆ PPolyOn encBits) ↔ ∃ D : Description,
      ordinary (eulerTest h s) D.language.slice := Valid.np_transfer (valid_euler h s)

theorem place_criterion (Q : Place F) (hq : Odd (degree Q / Nat.gcd G.index (degree Q))) :
    (¬ NP encBits ⊆ PPolyOn encBits) ↔ ∃ D : Description,
      ordinary (placeTest h s Q) D.language.slice := Valid.np_transfer (valid_place h s Q hq)

end QGCT.Moments
