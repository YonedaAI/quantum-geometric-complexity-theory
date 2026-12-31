module

public import QGCT.Masking.NoiseEntries
public import QGCT.Masking.Dichotomy

/-!
# Polynomial bounds with a position budget for noise

Subtract the raw variation budget and one from the order before
applying the usual n / log n condition. Both comparison tables may
vary arbitrarily with the input width.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter

namespace Noise

variable {n k : ℕ} {ε : ℝ} {f g : BooleanFunction n}

theorem TVClose.symm (h : TVClose f g k ε) : TVClose g f k ε := by
  intro S hs
  have he (u) : mass (translates g) (translates f) S u =
      -mass (translates f) (translates g) S u := by simp [mass,Positions.Stencil.gap]
  have hh : supp (translates g) (translates f) S = supp (translates f) (translates g) S := by
    ext
    simp only [mem_supp,he,neg_ne_zero]
  simpa only [tv,variation,hh,he,abs_neg] using h S hs

variable {F G : Tables} {d r : ℕ → ℕ}

def Room (d r : ℕ → ℕ) : Prop :=
  Scale (fun n => d n - (r n + 1)) ∧ ∀ᶠ n in atTop, r n < 2 * 2^n

def Comparable (F G : Tables) : Prop :=
  (PolynomiallyBounded (fun n => size (F n)) ↔ PolynomiallyBounded (fun n => size (G n))) ∧
  (PolynomiallyBounded (fun n => batchSize (F n)) ↔
    PolynomiallyBounded (fun n => batchSize (G n)))

theorem Room.bounds (hd : Room d r)
    (h : ∀ᶠ n in atTop, TVClose (F n) (G n) (d n) ((r n : ℝ)/(2*2^n))) :
    ∃ e : ℕ, ∀ᶠ n in atTop,
      size (F n) ≤ reconstruction n (n^e) (size (G n)) ∧
      batchSize (F n) ≤ reconstruction n (n^e) (batchSize (G n)) := by
  obtain ⟨e,he⟩ := hd.1.resolves
  refine ⟨e,?_⟩
  filter_upwards [he,h,hd.2,eventually_ge_atTop 1] with n hn hh hr h1
  have hp := hn.pos
  exact hh.transfer hr (k := (d n - (r n+1))/2) (by omega) hp (pow_pos h1 _)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans hn)

theorem Room.transfer (hd : Room d r)
    (h : ∀ᶠ n in atTop, TVClose (F n) (G n) (d n) ((r n : ℝ)/(2*2^n))) :
    (PolynomiallyBounded (fun n => size (G n)) → PolynomiallyBounded (fun n => size (F n))) ∧
    (PolynomiallyBounded (fun n => batchSize (G n)) →
      PolynomiallyBounded (fun n => batchSize (F n))) := by
  obtain ⟨e,he⟩ := hd.bounds h
  constructor
  · intro hg
    exact (reconstruction_poly hg (B := fun n => n^e) (by fun_prop)).mono
      (he.mono fun _ hn => hn.1)
  intro hg
  exact (reconstruction_poly hg (B := fun n => n^e) (by fun_prop)).mono
    (he.mono fun _ hn => hn.2)

theorem Room.tv (hd : Room d r)
    (h : ∀ᶠ n in atTop, TVClose (F n) (G n) (d n) ((r n : ℝ)/(2*2^n))) :
    Comparable F G := by
  obtain ⟨hs,hp⟩ := hd.transfer h
  obtain ⟨hs',hp'⟩ := hd.transfer (h.mono fun _ hn => hn.symm)
  exact ⟨⟨hs',hs⟩,⟨hp',hp⟩⟩

theorem Room.entries (hd : Room d r) {e : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, EntryClose (F n) (G n) (d n) (e n))
    (he : ∀ᶠ n in atTop, (e n * 2^n)^2 ≤ (r n : ℝ)) : Comparable F G := by
  apply hd.tv
  filter_upwards [h,he] with n hn he'
  exact tvClose_iff.mpr (hn.bounded he')

end Noise

end QGCT.Masking
