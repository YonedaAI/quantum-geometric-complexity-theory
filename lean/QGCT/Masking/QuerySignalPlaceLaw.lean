module

public import QGCT.Masking.QuerySignalArithmetic

/-!
# A single finite-field place and two extreme families of coherent experiments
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

open Mixed (once)

variable {P : Prop} {L z : ℝ}

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s u : CosetSection H) {T : ℕ → ℕ}
variable {e e' V₀ : ℕ → ℝ} {δ : ℝ}

def localRead (R : Place K) (D : ℕ → ℕ) (e : ℕ → ℝ) : Magnitude.Tests :=
  fun n f g => ∀ S,
    |Recovery.localData h s R n (D n) f S - Recovery.localData h u R n (D n) g S| /
      (2^n)^(Nat.gcd H.index (degree R)) ≤ e n

theorem localRead_eq (R : Place K) (D : ℕ → ℕ) (he : ∀ n, 0 ≤ e n) :
    localRead h s u R D e = ReadsAt (window D (Nat.gcd H.index (degree R))
      (Magnitude.active H R)) (commonGauge e) := by
  funext n f g
  apply propext
  constructor
  · rintro hh d _ ⟨hd,hp,rfl⟩ xs
    obtain ⟨S,hS⟩ := Recovery.through_distinct (n := n) (ℓ := D n)
      ⟨⟨d,Nat.lt_succ_of_le hd⟩,xs⟩
    have hv := hh S
    rw [Recovery.localData_eq h s hp,Recovery.localData_eq h u hp] at hv
    have hi (v : BooleanFunction n) : moment v xs = Recovery.distinct n (D n) v S := hS v
    rwa [discrepancy,hi,hi]
  intro hh S
  by_cases ho : Magnitude.active H R
  · rw [Recovery.localData_eq h s ho,Recovery.localData_eq h u ho]
    have ht := hh _ _ ⟨S.property,ho,rfl⟩ (Recovery.labels S.val)
    rw [discrepancy] at ht
    exact ht
  have ht := (probeFactor_eq_iff h s u (parityProbe (translates f) S.val)
    (parityProbe (translates g) S.val) R).mpr (Or.inl (Nat.not_odd_iff_even.mp ho))
  rw [Recovery.localData,Recovery.localData,ht,sub_self,abs_zero,zero_div]
  exact he _

theorem place_interleaving (R : Place K) (hh : Bracketed M V₀ e' r)
    (hα : 0<α) (hl : α<1) (hr : r≤1) (ha : Base A) (hf : Subfull A)
    (hd : PolynomiallyBounded D) (he : ∀ n, 0≤e n)
    (hv : ∀ᶠ n in atTop, (thresholdFee r:ℝ) ≤ V₀ n)
    (hε : ∀ᶠ n in atTop, 0≤e' n ∧ e' n*2^width α n ≤ 1)
    (hc : Coverage A (paidDepth V₀ r)) :
    let active := Odd (degree R / Nat.gcd H.index (degree R))
    DepthClassification α A r (pair (localRead h s u R D e) M)
      (∃ d : ℕ, ∀ᶠ n in atTop,
        ((active ∧ 2^(r+1) ≤ D n) ∧ e n*2^n ≤ (A n:ℝ)^d) ∨
          e' n*2^n ≤ (A n:ℝ)^d*V₀ n) := by
  have hw := window_cap hd (Nat.gcd H.index (degree R)) (Magnitude.active H R)
  have hp : CloudAt α r := by
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
    · exact dense_cloud_zero hα hl
    exact dense_cloud_one hα hl
  rw [localRead_eq h s u R D he]
  have hx := (minimal_law hh hp hα hl ha (evenCap_window hw)
    (NonnegOn.common _ (Eventually.of_forall he)) hv hε hc).iff
      (sensitivity_iff ha hf hw (Eventually.of_forall he)
        (hv.mono fun _ hn => lt_of_lt_of_le (by exact_mod_cast thresholdFee_pos r) hn))
  have ht (n : ℕ) : Present (window D (Nat.gcd H.index (degree R)) (Magnitude.active H R)) r n ↔
      Magnitude.active H R ∧ 2^(r+1)≤D n :=
    window_status (Nat.gcd_pos_of_pos_right _ (degree_pos R)) n (D n) r _
  exact hx.iff (by simp only [Alternates,ht];rfl)

theorem place_two_tests (R : Place K) (hα : 0<α) (hl : α<1) (hr : r≤1)
    (hd : PolynomiallyBounded D) (he : ∀ n, 0≤e n)
    (hv : ∀ᶠ n in atTop, (thresholdFee r:ℝ) ≤ V₀ n)
    (hε : ∀ᶠ n in atTop, 0≤e' n ∧ e' n*2^width α n ≤ 1)
    (hc : Coverage id (paidDepth V₀ r)) :
    let active := Odd (degree R / Nat.gcd H.index (degree R))
    DepthClassification α id r (pair (localRead h s u R D e) (extremes V₀ e' r))
      (∃ d : ℕ, ∀ᶠ n in atTop,
        ((active ∧ 2^(r+1) ≤ D n) ∧ e n*2^n ≤ (n:ℝ)^d) ∨
          e' n*2^n ≤ (n:ℝ)^d*V₀ n) :=
  place_interleaving h s u R (extremes_bracket (hv.mono fun _ hn =>
    le_trans (by positivity) hn) _ _) hα hl hr (Eventually.of_forall fun _ => le_rfl)
      power_domination hd he hv hε hc

end Coherent.Quotients.Fusion

end QGCT.Masking
