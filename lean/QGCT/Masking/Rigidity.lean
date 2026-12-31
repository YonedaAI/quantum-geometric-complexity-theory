module

public import QGCT.Masking.RigidityFixed

/-!
# Translation reconstruction, with and without a prescribed count

The ordinary unrestricted cutoff agrees with Luke Pebody,
*Set Reconstruction on the Hypercube*, Discrete Analysis (2017),
[doi 10.19086/da.2108](https://doi.org/10.19086/da.2108).
Our hypotheses are equalities of translated sign moments through
the specified order. The proof keeps the acceptance count explicit.
It also gives sample-dependent involutions for the counterexamples.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity QGCT.Moments QGCT.Batch QGCT.Voting
open Cslib.Circuits
open Cslib.Circuits.Boolean (interpretation)

variable {n d t : ℕ} {f g : BooleanFunction n}

theorem IsTranslate.symm (h : IsTranslate f g) : IsTranslate g f := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨a,funext fun x => congrArg g ?_⟩
  funext
  simp [shift]

theorem IsTranslate.sample (h : IsTranslate f g) (d : ℕ) : SampleAgreement f g d := by
  obtain ⟨a,rfl⟩ := h
  intro ℓ _ xs
  refine ⟨translate a,fun x => ?_,fun b i => ?_⟩
  · funext; simp [shift]
  exact congrArg g (by funext; simp [shift])

theorem IsTranslate.size_le (h : IsTranslate f g) : size f ≤ size g + n := by
  obtain ⟨a,rfl⟩ := h
  rw [Nat.add_comm]
  exact (complexity_comp_le (I := interpretation) (shift a) (single g)).trans
    (Nat.add_le_add_right (shift_size a) _)

theorem IsTranslate.price_le (h : IsTranslate f g) : maximumPrice {f} ≤ maximumPrice {g} + n := by
  obtain ⟨a,rfl⟩ := h
  rw [add_comm]
  exact (maximum_singleton (shift a) g).trans
    (add_le_add_left ((maximum_cost _).trans (Nat.cast_le.mpr (shift_coordinates a))) _)

theorem SignedTranslate.price_le (h : SignedTranslate f g) :
    maximumPrice {f} ≤ maximumPrice {g} + n + 1 := by
  obtain ⟨a,b,rfl⟩ := h
  exact shifted_price g a b

theorem fixed_count_rigidity (hd : 1 ≤ d) (hl : ¬ CountRange n d (Phase.count f)) :
    Agreement f g d ↔ IsTranslate f g :=
  ⟨fun h => by_contra fun hn => hl (h.countRange_pos hd hn),fun h => (h.sample d).agreement⟩

theorem agreement_iff_translate (hn : n < d + Nat.clog 2 (d+1)) :
    Agreement f g d ↔ IsTranslate f g := by
  have hd : 1 ≤ d := by
    by_contra! hz
    rw [show d = 0 by omega] at hn
    simp at hn
  exact fixed_count_rigidity hd fun h => hn.not_ge (h.width hd)

/-- The usual sharp reconstruction threshold, phrased at a fixed order. -/
theorem translation_rigidity_iff (n d : ℕ) :
    (∀ f g : BooleanFunction n, Agreement f g d → IsTranslate f g) ↔
      n < d + Nat.clog 2 (d+1) := by
  constructor
  · intro hu
    by_contra! hn
    obtain ⟨f,g,h,he⟩ := exists_nontranslate hn
    exact he (hu f g h.agreement)
  exact fun hn _ _ => (agreement_iff_translate hn).mp

theorem sample_rigidity_iff (n d : ℕ) :
    (∀ f g : BooleanFunction n, SampleAgreement f g d → IsTranslate f g) ↔
      n < d + Nat.clog 2 (d+1) := by
  constructor
  · intro hu
    by_contra! hn
    obtain ⟨f,g,h,he⟩ := exists_nontranslate hn
    exact he (hu f g h)
  exact fun hn _ _ h => (agreement_iff_translate hn).mp h.agreement

theorem CountRange.width_unbalanced (hd : 1 ≤ d) (h : CountRange n d t) (hu : 2*t ≠ 2^n) :
    d + Nat.clog 2 (d+2) ≤ n := by
  have hw := h.width hd
  have hn : d ≤ n := by omega
  have hp : 0 < (d+1)*2^(d-1) := by positivity
  have hl := le_min_iff.mp h.2
  have he : (d+1)*2^d < 2^n := by
    rw [show 2^d = 2^(d-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hd], ← mul_assoc]
    omega
  have hc : Nat.clog 2 (d+2) ≤ n-d := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    change d+1 < 2^(n-d)
    exact Nat.lt_of_mul_lt_mul_right
      (show (d+1)*2^d < 2^(n-d)*2^d by rw [← pow_add,Nat.sub_add_cancel hn]; exact he)
  omega

/-- Excluding the half-filled cube strengthens the numerical condition
by one unit inside the logarithm. -/
theorem unbalanced_rigidity_iff (n : ℕ) (hd : 1 ≤ d) :
    (∀ f g : BooleanFunction n, 2*Phase.count f ≠ 2^n → Agreement f g d → IsTranslate f g) ↔
      n < d + Nat.clog 2 (d+2) := by
  constructor
  · intro hu
    by_contra! hn
    let t := (d+1)*2^(d-1)
    have hc : d+2 ≤ 2^(n-d) :=
      (Nat.clog_le_iff_le_pow (by decide)).mp (by omega)
    have ht : 2*t < 2^n := by
      calc
        2*t = (d+1)*2^d := by
          unfold t
          rw [show 2^d = 2^(d-1)*2 by rw [← pow_succ,Nat.sub_add_cancel hd]]
          ring
        _ < (2^(n-d))*2^d := Nat.mul_lt_mul_of_pos_right hc (by positivity)
        _ = _ := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
    have hr : CountRange n d t := ⟨dvd_mul_left _ _,le_min le_rfl (show t ≤ 2^n-t by omega)⟩
    obtain ⟨f,g,hf,_,ha,hm⟩ := hr.exists_pair hd
    exact hm (hu f g (by rw [hf];exact ht.ne) ha.agreement)
  intro hn f g hu ha
  by_contra hm
  exact hn.not_ge ((ha.countRange_pos hd hm).width_unbalanced hd hu)

end QGCT.Masking
