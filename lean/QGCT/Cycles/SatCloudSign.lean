module

public import QGCT.Cycles.SatCloudWindow

/-!
# A bounded additive loss for the necessary real sign order

A cloud target of a(n+1)^e is exceeded whenever the sign order is
more than 2e+2 below the free dimension, eventually at every length.
The module also gives the tagged-majority result for the same compact
binary panels.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace PolynomialPanel

namespace Compact

open Filter

theorem finite_cloud (hn : 1 ≤ halfWidth n) (h : Threshold f n k)
    (hd : k+2*r < 2*halfWidth n) {M : ℕ}
    (hs : 4*M*r.factorial < (2*halfWidth n+1-r)^r) :
    ∃ z > M, Nonempty (Cloud f n z) := by
  obtain ⟨p,q,hl⟩ := panel_cover hn
  exact robust hl (fun u => matrix_truth u) (orthogonal _ _ _ _)
    (layout _ _ _ (by omega)) h hd hs

theorem uniform_clouds (a e : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (f : Word → Bool) (k : ℕ), Threshold f n k →
      k+2*e+2 < 2*halfWidth n → ∃ z > a*(n+1)^e, Nonempty (Cloud f n z) := by
  filter_upwards [plenty a e] with n hh
  intro f k h hd
  exact finite_cloud hh.1 h (by omega) hh.2

theorem assisted_sign (ha : Assisted f d) :
    ∀ᶠ n : ℕ in atTop, ∀ k, Threshold f n k → 2*halfWidth n ≤ k+4*d+2 := by
  filter_upwards [uniform_clouds 36 (d*2)] with n hn
  intro k h
  by_contra! hk
  obtain ⟨_,hr,⟨C⟩⟩ := hn f k h (by omega)
  exact hr.not_ge (C.bound ha)

theorem sign_clouds (h : ∀ c, ∃ᶠ n : ℕ in atTop, ∃ k,
    Threshold f n k ∧ k+c < 2*halfWidth n) (a e N : ℕ) :
    ∃ n ≥ N, ∃ z > a*(n+1)^e, Nonempty (Cloud f n z) := by
  obtain ⟨n,⟨k,hs,hk⟩,hn,hu⟩ := ((h (2*e+2)).and_eventually
    ((eventually_ge_atTop N).and (uniform_clouds a e))).exists
  exact ⟨n,hn,hu _ _ hs (by omega)⟩

theorem tagged {m : ℕ} (hm : 2 ≤ m) (h : Threshold f (QGCT.Relay.width m) k)
    (hw : 4*(k+1)^2 ≤ 3*halfWidth m+1) (q : ℕ) : Mixed f m q := by
  have hk : k < 2*halfWidth m := by nlinarith
  obtain ⟨p,z,hl⟩ := panel_cover (by omega : 1 ≤ halfWidth m)
  exact mixed_even hl (fun u => matrix_truth u) (layout _ _ _ (by omega)) h hk hw hm q


end Compact

end PolynomialPanel

end CloudGeometry

end QGCT.Cycles
