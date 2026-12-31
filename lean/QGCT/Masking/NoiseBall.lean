module

public import QGCT.Masking.NoiseRadius

/-!
# Pricing all small changes to a prescribed table

A Hamming ball of radius r contains a full r-dimensional cube. Its
most expensive member must pay for this much information. This works
around every prescribed center and does not use its symmetries.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Batch QGCT.Voting Filter

namespace Noise

variable {n r : ℕ}

theorem edits_card (g : BooleanFunction n) (hr : r ≤ 2^n) :
    2^r ≤ {f : BooleanFunction n | edits f g ≤ r}.ncard := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (BitString n)))
    (n := r) (by simpa [BitString] using hr)
  let f : (A → Bool) → BooleanFunction n :=
    fun h x => if hx : x ∈ A then h ⟨x,hx⟩ else g x
  have hi : Function.Injective f := by
    intro h p he
    funext x
    simpa [f,x.property] using congrFun he x.val
  have hc : (Set.range f).ncard = 2^r := by
    rw [Set.ncard_range_of_injective hi]
    simp [Nat.card_eq_fintype_card,ha]
  rw [← hc]
  apply Set.ncard_mono
  rintro _ ⟨h,rfl⟩
  change edits (f h) g ≤ r
  rw [edits,← ha]
  apply card_le_card
  intro x hx
  by_contra hn
  exact (mem_filter.mp hx).2 (by simp [f,hn])

theorem ball_price (g : BooleanFunction n) (hr : r ≤ 2^n) :
    ∃ f, edits f g ≤ r ∧ r ≤ classExponent n (batchSize f) := by
  let S := {f : BooleanFunction n | edits f g ≤ r}
  have hs : S.Nonempty := ⟨g,by simp [S,edits]⟩
  obtain ⟨f,hf,hmax⟩ := Set.exists_max_image S (fun f => maximumPrice {f}) (Set.toFinite _) hs
  let T := {u : BooleanFunction n | maximumPrice {u} ≤ (batchSize f:ℝ)}
  have hst : S ⊆ T := fun u hu => (hmax u hu).trans (Nat.le_ceil _)
  have ht : T.ncard ≤ 2 ^ classExponent n (batchSize f) := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact class_card n _
  refine ⟨f,hf,?_⟩
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((edits_card g hr).trans ((Set.ncard_mono hst).trans ht))

variable {F G : Tables} {p : ℕ → ℕ}

theorem poly_of_edits (hg : PolynomiallyBounded (fun n => size (G n)))
    (hp : PolynomiallyBounded p) (h : ∀ᶠ n in atTop, edits (F n) (G n) ≤ p n) :
    PolynomiallyBounded (fun n => size (F n)) := by
  have hh : PolynomiallyBounded (fun n => size (G n) + p n * (2*n+2) + 5) := by fun_prop
  apply hh.mono
  filter_upwards [h] with n hn
  exact (edits_cost (F n) (G n)).trans (by gcongr)

def Admissible (e : ℕ → ℝ) : Prop := ∀ᶠ n in atTop, 0 ≤ e n ∧ e n ≤ 1/8

def SparseScale (T : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  PolynomiallyBounded (fun n => radius n (T n) (e n))

theorem ball_test (G : Tables) (T : ℕ → ℕ) {e : ℕ → ℝ} (he : Admissible e) :
    ∃ F : Tables, (∀ᶠ n in atTop, edits (F n) (G n) ≤ radius n (T n) (e n) ∧
      TVClose (F n) (G n) (2*T n) (e n) ∧ EvenClose (F n) (G n) (T n) (e n)) ∧
      (PolynomiallyBounded (fun n => batchSize (F n)) → SparseScale T e) := by
  choose F hf hp using fun n => ball_price (G n) (min_le_right (radius n (T n) (e n)) (2^n))
  refine ⟨F,?_,fun h => ?_⟩
  · filter_upwards [he] with n hn
    have hh := (hf n).trans (min_le_left _ _)
    exact ⟨hh,radius_close hn.1 hh⟩
  apply (classExponent_poly h).mono
  filter_upwards [he] with n hn
  simpa only [min_eq_left (radius_le (n := n) (k := T n) hn.1 (by linarith [hn.2]))] using hp n

theorem easy_center_test (hg : PolynomiallyBounded (fun n => size (G n)))
    (T : ℕ → ℕ) {e : ℕ → ℝ} (he : Admissible e) :
    ∃ F : Tables, (∀ᶠ n in atTop, TVClose (F n) (G n) (2*T n) (e n) ∧
        EvenClose (F n) (G n) (T n) (e n)) ∧
      (PolynomiallyBounded (fun n => size (F n)) ↔ SparseScale T e) ∧
      (PolynomiallyBounded (fun n => batchSize (F n)) ↔ SparseScale T e) := by
  obtain ⟨F,hf,hp⟩ := ball_test G T he
  have hs : SparseScale T e → PolynomiallyBounded (fun n => size (F n)) :=
    fun h => poly_of_edits hg h (hf.mono fun _ hn => hn.1)
  exact ⟨F,hf.mono fun _ hn => hn.2,
    ⟨fun h => hp (batch_poly_of_size h),hs⟩,⟨hp,fun h => batch_poly_of_size (hs h)⟩⟩

end Noise

end QGCT.Masking
