module

public import QGCT.NameGrowth.Decay
public import QGCT.NameGrowth.Tails
public import QGCT.NameGrowth.Populations
public import QGCT.NameGrowth.Tilt

/-!
# Exponential concentration of lengths under adversarial selection

The population can be any large enough family, even if the rule for
choosing it depends on the circuit. The length threshold is fixed before
the limit and can be any nonnegative real multiple of the square root.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Real Finset
open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.SatEntropy QGCT.Quantum.SatRobust
open scoped Topology Classical

namespace QGCT.NameGrowth

variable {c : ℕ} {F : ℕ → Finset (Finset ℕ)}

theorem Populated.typical (hf : Populated c F) : Typical c F := by
  intro x hx δ hd
  obtain ⟨θ,η,hθ,hη,h⟩ := tilt_choice c hx hd
  refine ⟨η/2,half_pos hη,?_⟩
  have hp := hf.1.mono (fun _ h => h.2)
  filter_upwards [h,hf.1,absorb hf.2 hp hη,eventually_ge_atTop 1] with L hl hu hh hL
  refine le_trans (bound_far (F L) hL hθ hl.1 hl.2 ?_) hh
  intro s r G hG hs
  exact tilted hL s r (hG.trans hu.1) hs

theorem all_typical (c : ℕ) : Typical c (family c) := (family_populated c).typical

theorem unit_typical : Typical 11 unitKeys := unit_populated.typical

theorem raw_typical : Typical 1 (fun L => univ.image (@keys (L-1))) :=
  raw_populated.typical

theorem errors_typical {σ : ℕ → Signature} (C : ∀ L : ℕ, Circuit (σ L) L 1)
    (B : ∀ L, Interpretation (σ L) Bool)
    (hh : ∀ᶠ L in atTop, (C L).FanInAtMost 2 ∧ (C L).size + 426 ≤ L) :
    Typical 11 (fun L => (wrong (C L) (B L)).image keys) :=
  (errors_populated C B hh).typical

theorem antichain_typical {σ : ℕ → Signature} (C : ∀ L : ℕ, Circuit (σ L) L 1)
    (B : ∀ L, Interpretation (σ L) Bool)
    (hh : ∀ᶠ L in atTop, (C L).FanInAtMost 2 ∧ (C L).size + 426 ≤ L)
    (A : ℕ → Finset (Finset ℕ))
    (hA : ∀ᶠ L in atTop, A L ⊆ (wrong (C L) (B L)).image keys ∧
      (A L).card = errorWidth (C L) (B L)) : Typical 11 A :=
  (antichain_populated C B hh A hA).typical

end QGCT.NameGrowth
