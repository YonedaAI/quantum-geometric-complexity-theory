module

public import QGCT.Supplement.Decoder
public import QGCT.Supplement.Zero
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import all CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.PolyTime

/-!
# Five-row budget with two blank keys

Two sources on a symbol differ either in state or on an observed
work cell. The slack after charging the two pairs pays at most two units.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 500
open scoped Classical BigOperators
open Finset

namespace QGCT.TapePrice

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Complexity.UniformDiagonalization
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open QGCT.Prefix QGCT.First QGCT.Fourth
open QGCT.Transit (limited)
open QGCT.Longer.Zero (found Tight)
variable {i : ℕ} {a e z : Entry}

/-- The work budget and the costs of the two pairs constrain even
unused actions, since all distinct table rows enter the bill. -/
theorem tight (h : Matches sat 4 i) (hi : i+1 < 2^493)
    (hd : ¬limited (descAt i))
    (hinit : fires (descAt i) (init (descAt i)) (some 1) a)
    (he : takes (descAt i) (some 1) e)
    (hae : a.1 ≠ e.1) (hz : passes (descAt i) 0 z)
    (hr : a.2.inputTape ≠ .pos → e.2.inputTape = .pos)
    (hh : ∃ u v, takes (descAt i) none u ∧ takes (descAt i) none v ∧ u.1 ≠ v.1) :
    Tight (descAt i) a e z := by
  have ha := hinit.takes (complete _)
  have hai : a.1.state = (descAt i).q₀ := by
    obtain ⟨q,hq,hf,_⟩ := hinit
    change some (descAt i).q₀ = some q at hq
    rw [(locate_spec hf).2]
    exact (Option.some.inj hq).symm
  obtain ⟨u,hx,hl,hui,_⟩ := starts ((matched h (by simp : ([] : List Bool).length ≤ 4)).mpr nil_yes)
  have hu : takes (descAt i) none u := ⟨hx,hl⟩
  obtain ⟨v,hv,huv⟩ := other_row hh u
  have hs := compact_budget h hi hd ha he hae hz hu hv huv
  have hx := reserve_pair hu hv hd huv
  have hy := reserve_pair ha he hd hae
  have hw := total_le hd
  have hm : 2 ≤ movement a.2 + movement e.2 := by
    by_cases hp : a.2.inputTape = .pos
    · rw [movement,hp,ite_eq_right (by decide)]
      omega
    rw [show movement e.2 = 2 by rw [movement,hr hp,ite_eq_right (by decide)]]
    omega
  have hw' : work (descAt i) ≤ 8 := by omega
  obtain ⟨hmk,hng,hps⟩ := component_costs hd hw'
  refine ⟨?_,?_,?_,?_,?_,hmk,hng,hps⟩
  · by_contra ht
    have h₁ := mt (fun hu' => ((reserve_spec hu hd).2 hu').2.2) ht
    have h₂ := mt (fun hv' => ((reserve_spec hv hd).2 hv').2.2) ht
    have h₃ := mt (fun hz' => ((reserve_spec hz.1 hd).2 hz').2.2) ht
    omega
  · have h₁ := (reserve_spec hu hd).1
    have h₂ := (reserve_spec ha hd).1
    omega
  · have := (reserve_spec hz.1 hd).1
    omega
  · intro _ hnext
    have h₁ := (reserve_spec he hd).1
    rw [successor,hnext,Option.getD_some] at hs
    omega
  · intro hn r hfr hp
    obtain ⟨w,hww,hrw⟩ := other_row hh r
    have hl := compact_budget h hi hd ha he hae hz hfr.1 hww hrw
    have hb := reserve_pair hfr.1 hww hd hrw
    have he' := hr (by rw [hn]; decide)
    rw [show movement r.2 = 2 by rw [movement,hp,ite_eq_right (by decide)],
        show movement a.2 = 2 by rw [movement,hn,ite_eq_right (by decide)],
        show movement e.2 = 2 by rw [movement,he',ite_eq_right (by decide)]] at hl
    omega

end QGCT.TapePrice
