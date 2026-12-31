module

public import QGCT.Masking.QueryCycleGap

/-!
# Power and order in the same preservation criterion

A polynomial envelope on the schedule is only needed for the
precision converse. The sufficient condition uses a single measured
even order. Both gate size and price obey the same implications.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Cycles

open Magnitude

variable {U : ℕ → Set ℕ} {c : ℕ} {w : ℝ}

def Envelope (U : ℕ → Set ℕ) :=
  ∃ D, PolynomiallyBounded D ∧ ∀ᶠ n in atTop, ∀ m ∈ U n, m ≤ D n

def Accept (U : ℕ → Set ℕ) (c : ℕ) (w : ℝ) : Tests :=
  fun n f g => ∀ m ∈ U n, Close f g c m (w^n)

def Both (T : Tests) := Magnitude.Preserves T size ∧ Magnitude.Preserves T batchSize

theorem both_iff {T : Tests} : Both T ↔
    ∀ f g : Tables, (∀ᶠ n in atTop, T n (f n) (g n)) → Noise.Comparable f g :=
  ⟨fun h f g hh => ⟨h.1 f g hh,h.2 f g hh⟩,
    fun h => ⟨fun f g hh => (h f g hh).1,fun f g hh => (h f g hh).2⟩⟩

theorem sufficient (hc : 0 < c) (hu : Enough U)
    (hw : w^2 < (2:ℝ)^(c-1) ∨ Odd c ∧ w^2 ≤ (2:ℝ)^(c-1)) :
    Both (Accept U c w) := by
  obtain ⟨r,hr,hm⟩ := enough_iff.mp hu
  rw [both_iff]
  intro f g h
  have hh : ∀ᶠ n in atTop, Close (f n) (g n) c (2*r n) (w^n) :=
    (h.and hm).mono fun _ hn => hn.1 _ hn.2
  rcases hw with he|⟨ho,he⟩
  · exact strict_scale hc he hr hh
  exact odd_scale ho he hr hh

theorem endpoint (hc : 0 < c) (hw : w^2 ≤ (2:ℝ)^(c-1))
    {r : ℕ → ℕ} (hr : Scale r)
    (hu : ∀ᶠ n in atTop, ∃ t ≥ (n+1)*r n, 2*t ∈ U n) :
    Both (Accept U c w) := by
  rw [both_iff]
  intro f g h
  apply endpoint_scale hc hw hr
  filter_upwards [h,hu] with n hn hh
  obtain ⟨t,ht,he⟩ := hh
  exact (hn _ he).lower ht

theorem required (hc : 0 < c) (hw : 0 < w) (hu : Envelope U)
    (h : Magnitude.Preserves (Accept U c w) size ∨ Magnitude.Preserves (Accept U c w) batchSize) :
    Enough U ∧ w^2 ≤ (2:ℝ)^(c-1) := by
  constructor
  · let T : Tests := fun n => Signed (U n)
    have hh : Measures U T :=
      ⟨fun _ _ _ h => h,fun _ _ _ h d hd xs => congrArg abs (h d hd xs)⟩
    have ha (n f g) (he : T n f g) : Accept U c w n f g := by
      intro m hm xs
      rw [he m hm xs,sub_self,abs_zero]
      positivity
    apply hh.necessary
    exact h.imp (fun hp f g ht => hp f g (ht.mono fun n => ha n _ _))
      (fun hp f g ht => hp f g (ht.mono fun n => ha n _ _))
  by_contra! he
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨D,hd,hu⟩ := hu
  obtain ⟨f,g,hg,hm,hf⟩ := Oscillation.gap (c := c) hd hw he
  have ht : ∀ᶠ n in atTop, Accept U (c+1) w n (f n) (g n) :=
    (hm.and hu).mono fun n hn m hmem => hn.1 m (hn.2 m hmem)
  rcases h with hp|hp
  · obtain ⟨n,_,hn⟩ := (hf _ ((hp f g ht).mpr hg)).exists
    exact hn.false
  obtain ⟨n,hn,_⟩ := (hf _ ((hp f g ht).mpr (batch_poly_of_size hg))).exists
  exact hn.not_ge (Nat.le_ceil _)

theorem classify (hc : 0 < c) (hw : 0 < w) (hu : Envelope U)
    (he : Odd c ∨ w^2 ≠ (2:ℝ)^(c-1)) :
    let ok := Enough U ∧ w^2 ≤ (2:ℝ)^(c-1)
    (Magnitude.Preserves (Accept U c w) size ↔ ok) ∧ (Magnitude.Preserves (Accept U c w) batchSize ↔ ok) := by
  have hi (h : Enough U ∧ w^2 ≤ (2:ℝ)^(c-1)) : Both (Accept U c w) := by
    apply sufficient hc h.1
    exact he.symm.imp (fun hn => lt_of_le_of_ne h.2 hn) (fun ho => ⟨ho,h.2⟩)
  exact ⟨⟨fun h => required hc hw hu (.inl h),fun h => (hi h).1⟩,
    ⟨fun h => required hc hw hu (.inr h),fun h => (hi h).2⟩⟩

end Coherent.Cycles

end QGCT.Masking
