module

public import QGCT.Masking.QueryProfileTree

/-!
# A uniform reconstruction rule at every even half-order

The factor for differentiating through a fixed-depth tree multiplies
the precision overhead. Both enter only as constants in the exponent
of the cost bound.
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

theorem derive (Z : ℕ → Test) (hl : α ≤ 1) (hz : ∀ n, Rule (Z n)) (hp : 0 < p)
    (hs : ∀ r, ∀ᶠ n in atTop, ∀ t, 2^(r+1) ≤ t → 2*t ∈ U n →
      ∀ f g, Tree (width α n) r g → M n f g →
        ∃ s ≥ t, Z n n f g s ∧ Shared (width α n) (r+1) f g)
    (he : ∀ᶠ n in atTop, ∀ u, 2 ≤ u → ∀ k, Resolves (width α n) u k →
      Leaf (Z n) (width α n) c (p*k) u) :
    Transfer α U M := by
  intro r
  let j := 2^(r+1)*p
  refine ⟨fun x => tableBound x j + treeCost x c (ceiling x j) (r+1) x,?_,?_⟩
  · have ht := tableBound_poly j
    have hu := treeCost_poly j c (r+1) (show PolynomiallyBounded (fun x => x) by fun_prop)
    fun_prop
  filter_upwards [hs r,he] with n hn hh
  intro t ht x hx h f g hg hm
  rcases lt_or_ge t j with ht'|ht'
  · exact (small_order hx h ht').weaken (Nat.le_add_right ..)
  obtain ⟨s,hst,hd,hw⟩ := hn t ((Nat.le_mul_of_pos_right _ hp).trans ht') ht f g hg hm
  have hj : 0 < j := by unfold j; positivity
  have hv := hh (ceiling x j) (ceiling_two h hj) (t/j)
    (ceiling_resolves h (within hl n) hj ht')
  have ht'' : 2^(r+1)*(p*(t/j)) ≤ s := by
    rw [← mul_assoc]
    exact (Nat.mul_div_le t j).trans hst
  exact ((hz n).both hd hw (within hl n) hx ht'' hv).weaken (Nat.le_add_left ..)

def momentTest (c : ℕ) (ε : ℝ) : Test :=
  fun _ f g t => Near f g c (2*t) ε

theorem moment_rule (c : ℕ) (ε : ℝ) : Rule (momentTest c ε) :=
  ⟨fun h => Near.restrict h,fun h hh hg => Near.descend h hh hg,fun h => Near.symm h⟩

def supportedTest (c q : ℕ) (ε : ℝ) : Test :=
  fun _ f g t => Data f g c t q ε ∧ Data g f c t q ε

theorem supported_rule (c q : ℕ) (ε : ℝ) : Rule (supportedTest c q ε) :=
  ⟨fun h a => ⟨h.1.diff a,h.2.diff a⟩,fun h hf hg => ⟨h.1.descend hf hg,h.2.descend hg hf⟩,
    fun h => h.symm⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
