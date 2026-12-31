module

public import QGCT.Moments.Orbit
public import QGCT.Moments.Layouts
public import QGCT.Moments.Arithmetic
public import QGCT.Moments.Interference

/-!
# Simultaneous realizations of the public threshold

Each equivalence is for the same list of input rows, including repetitions,
and the same labels. The list is chosen once for the entire test family.
All tensor/pricing and arithmetic parameters may be chosen independently
of that list. No effective search or precision assumption is made.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Cslib FiniteField PowerSeries Filter
open QGCT.Langlands QGCT.Langlands.Arithmetic QGCT.TensorPricing
open scoped PowerSeries.WithPiTopology

namespace QGCT.Moments

variable {n m k : ℕ} (f : BooleanFunction n) (z : Fin m → BitString n)
    (H : BooleanFunction n → Prop)

def Pass (k : ℕ) (D : Probe n m) (H : BooleanFunction n → Prop) :=
  ∀ g, H g → D.Below g k

theorem detects_pass : Detects k m f H ↔ ∃ z : Fin m → BitString n, Pass k (labelled f z) H :=
  detects_iff f H

theorem pass_minor : Pass k (labelled f z) H ↔ (labelled f z).ByMinor k f H :=
  (minor_iff _ _ _).symm

theorem pass_equation : Pass k (labelled f z) H ↔ (labelled f z).BoundedEquation k f H :=
  (equation_iff _ _ _).symm

variable (D : Probe n m)

theorem pass_quantum (hm : 0 < m) : Pass k D H ↔
    ∀ g, H g → 2*(2:ℝ)^n * D.interference g k < 1 := by
  simp only [Pass, D.below_interference _ hm]

theorem pass_bias (hm : 0 < m) : Pass k D H ↔
    ∀ g, H g → 2*(2:ℝ)^n * (2*Phase.born (D.evenFlag g k)-1) < 1 := by
  simp only [Pass, D.below_born _ hm]

theorem pass_rank : Pass k D H ↔ ∀ g, H g → D.level g k < Probe.cutoff n m k := by
  simp only [Pass, D.below_rank]

variable {P : Type*} [PseudoMetricSpace P] (A : Sites P) (K : Type*) [Field K]

theorem pass_layouts (hm : 0 < m) : Pass k D H ↔
    ∃ t, ∀ g, H g → A.fits K (D.level g k) (Probe.cutoff n m k) t := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (Probe.uniform_block A K n k hm).exists
    exact ⟨t,fun g hg => (ht D.row D.label g).mp (h g hg)⟩
  rintro ⟨t,ht⟩ g hg
  exact (D.below_fits A K g hm).mpr ⟨t,ht g hg⟩

theorem layouts_iff_eventually (hm : 0 < m) : Pass k D H ↔
    ∀ᶠ t in atTop, ∀ g, H g → A.fits K (D.level g k) (Probe.cutoff n m k) t := by
  constructor
  · intro h
    filter_upwards [Probe.uniform_block A K n k hm] with t ht
    exact fun g hg => (ht D.row D.label g).mp (h g hg)
  intro h
  exact (pass_layouts _ _ _ _ hm).mpr h.exists

variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {e : ℕ} [NeZero e] {G : Subgroup (Gal(Extension F p e / F))}
    [Fintype (Gal(Extension F p e / F) ⧸ G)] [DecidableEq (Gal(Extension F p e / F) ⧸ G)]
    (h : 2 ∣ Nat.card G) (s : CosetSection G)

theorem pass_euler : Pass k D H ↔ ∀ g, H g →
    -2*(coeff 1 (∏' Q : Place F,
      (probeFactor h s (D.evenFlag g k) Q)⁻¹)).re < (Nat.card F:ℝ)*m^(2*k) := by
  simp only [Pass, D.below_euler h s]

theorem pass_place (Q : Place F) (hq : Odd (degree Q / Nat.gcd G.index (degree Q))) :
    Pass k D H ↔ ∀ g, H g →
      (2:ℝ)^Nat.gcd G.index (degree Q) *
        ‖coeff (degree Q) (probeFactor h s (D.evenFlag g k) Q)‖ <
      ((m:ℝ)^(2*k))^Nat.gcd G.index (degree Q) := by
  simp only [Pass, D.below_place h s _ Q hq]

end QGCT.Moments
