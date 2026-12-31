module

public import QGCT.Masking.QueryPromiseScale
public import QGCT.Masking.QuerySharpWidth
public import QGCT.Masking.QuerySharpHalf

/-!
# One sparse target with three distinct certification guarantees

A single labelled list separates one sparse target from each member
of an entire polynomial price class. Full one-sided certification
requires asymptotically half of the truth table in quantum bit calls,
even for a test positive at only one input. The matching upper test
works with small mean loss. Classical certificates at every positive
input need asymptotically all the entries. The target-orbit promise
requires only square-root growth up to polynomial factors.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch Noise Filter

namespace Coherent.Binary

def probeCount (k n s : ℕ) := tests n (boost k n) (classExponent n s)

theorem probeCount_pos (k n s : ℕ) : 0 < probeCount k n s := by
  unfold probeCount tests Game.samples boost
  positivity

theorem boost_poly (k : ℕ) : PolynomiallyBounded (boost k) := by
  unfold boost
  fun_prop

theorem probeCount_poly (k : ℕ) {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    PolynomiallyBounded (fun n => probeCount k n (s n)) := by
  have hc := classExponent_poly hs
  have hb := boost_poly k
  unfold probeCount tests Game.samples
  fun_prop

theorem sharp {s : ℕ → ℕ} (hs : PolynomiallyBounded s)
    (hl : ∀ᶠ n in atTop, 6*(n+1) ≤ s n) (k : ℕ) :
    PolynomiallyBounded (fun n => probeCount (k+1) n (s n)*(2*n+2)+6) ∧
    ∃ d : ℕ, ∀ᶠ n in atTop, 0 < parameter n d ∧
      ∃ (u : BooleanFunction n) (z : Fin (probeCount (k+1) n (s n)) → BitString n)
        (E : Experiment n (halfOrder n)),
        (∀ x ∉ univ.image z, u x = false) ∧
        size u ≤ probeCount (k+1) n (s n)*(2*n+2)+6 ∧ (s n:ℝ) < maximumPrice {u} ∧
        Joint (boost (k+1) n) u z (Cheap (s n)) E ∧
        CostlyLow (labelled u z) (halfOrder n) (parameter n d) ∧
        Broad (labelled u z) (halfOrder n) ((2^n)^(k+1)) (2^n/2) ∧
        Sandwich (boost (k+1) n) u z (halfOrder n) := by
  have hm := probeCount_poly (k+1) hs
  obtain ⟨d,hd⟩ := quantitative_lower hm (Eventually.of_forall fun _ => probeCount_pos ..)
  obtain ⟨e,he⟩ := classExponent_poly (reconstruction_poly hs (boost_poly (k+1)))
  refine ⟨by fun_prop,d,?_⟩
  filter_upwards [hd,he,hl,power_domination e,eventually_gt_atTop 0] with n hn hr hn' hu hpos
  obtain ⟨u,z,E,hz,hc,hp,h⟩ := sparse_at _ (boost_pos (k+1) n)
    (boost_resolves _ _) hn' (hr.trans_lt hu)
  have hlen := probeCount_pos (k+1) n (s n)
  exact ⟨hn.1,u,z,E,hz,hc,hp,h,hn.2 u z,boost_half hpos h.bounded hlen,
    h.sandwich (by omega) hlen (resolves n).pos (boost_pos ..) hz⟩

end Coherent.Binary

end QGCT.Masking
