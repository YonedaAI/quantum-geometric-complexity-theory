module

public import QGCT.Masking.QuerySignalRange

/-!
# Packing with a fixed depth promise on the cheap reference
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

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

def MassAt (α : ℝ) (r : ℕ) (M : Magnitude.Tests) (L : ℕ → ℕ) :=
  ∃ B, PolynomiallyBounded B ∧ ∀ᶠ n in atTop,
    ∃ (S : Set (BooleanFunction n)) (g : BooleanFunction n), g ∈ S ∧
      size g ≤ B n ∧ Tree (width α n) r g ∧ 2^(L n) ≤ S.ncard ∧
      ∀ f ∈ S, ∀ v ∈ S, M n f v

def PackingAt (α : ℝ) (r : ℕ) (A : ℕ → ℕ) (M : Magnitude.Tests) :=
  ∀ D, MassAt α r M D → Fits A D

structure DepthClassification (α : ℝ) (A : ℕ → ℕ) (r : ℕ) (M : Magnitude.Tests)
    (P : Prop) : Prop where
  gates : Retains size α A r M ↔ P
  prices : Retains batchSize α A r M ↔ P
  entropy : Entropy α r A M ↔ P
  packing : PackingAt α r A M ↔ P
  gaps : Obstruction α r A M ↔ ¬ P

theorem DepthClassification.iff {P Q : Prop} (h : DepthClassification α A r M P) (he : P ↔ Q) :
    DepthClassification α A r M Q :=
  ⟨h.gates.trans he,h.prices.trans he,h.entropy.trans he,h.packing.trans he,h.gaps.trans he.not⟩

theorem PackingAt.packing (h : PackingAt α r A M) : Packing α A M := by
  rintro D ⟨B,hB,hb⟩
  apply h
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with n hn
  obtain ⟨S,g,hg,hc,ht,hs,hh⟩ := hn
  exact ⟨S,g,hg,hc,ht r,hs,hh⟩

theorem Entropy.at_depth (h : Entropy α r A M) (ha : Base A) : PackingAt α r A M := by
  rintro D ⟨B,hB,hb⟩
  obtain ⟨H,hH,hh⟩ := h B (ha.poly hB)
  apply hH.weaken
  filter_upwards [hb,hh] with n hn hu
  obtain ⟨S,g,hg,hc,ht,hl,hm⟩ := hn
  have hs : S ⊆ fibre M n g := fun _ hf => hm _ hf _ hg
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hl.trans ((Set.ncard_mono hs).trans (hu g ht hc)))

theorem Classification.depth {P : Prop} (h : Classification α A r M P) (ha : Base A) :
    DepthClassification α A r M P :=
  ⟨h.gates,h.prices,h.entropy,⟨fun hp => h.packing.mp hp.packing,
    fun hp => (h.entropy.mpr hp).at_depth ha⟩,h.gaps⟩

theorem depth_of_retains (ha : Base A)
    (hr : Retains size α A r M ∨ Retains batchSize α A r M) : PackingAt α r A M := by
  rintro D ⟨B,hB,hb⟩
  let L (n : ℕ) (f g : BooleanFunction n) :=
    size g ≤ B n ∧ (Tree (width α n) r g ∧ M n f g) ∧ D n ≤ classExponent n (batchSize f)
  have hs : ∀ᶠ n in atTop, ∃ f g, L n f g := by
    filter_upwards [hb] with n hn
    obtain ⟨S,g,hg,hc,ht,hl,hh⟩ := hn
    obtain ⟨f,hf,hv⟩ := Noise.class_lower S hl
    exact ⟨f,g,hc,⟨ht,hh _ hf _ hg⟩,hv⟩
  have hu (n) : ∃ f g, (∃ f g, L n f g) → L n f g := by
    by_cases hh : ∃ f g, L n f g
    · obtain ⟨f,g,hg⟩ := hh
      exact ⟨f,g,fun _ => hg⟩
    exact ⟨emptyTable _,emptyTable _,fun h => (hh h).elim⟩
  choose f g hv using hu
  have hw := hs.mono fun n hn => hv n hn
  have hg := ha.poly (hB.mono (hw.mono fun _ hn => hn.1))
  have hh := hw.mono fun _ hn => hn.2.1
  have hp : Fits A (fun n => batchSize (f n)) := by
    rcases hr with hr|hr
    · exact ((hr f g hh).mpr hg).price
    exact (hr f g hh).mpr hg.price
  have hn : Fits A id := ha.poly (by fun_prop)
  apply (ha.apply (ha.sum hn hp)
    (show PolynomiallyBounded (fun n => 289*(n+1)^3) by fun_prop)).weaken
  exact hw.mono fun _ hv => hv.2.2.trans (classExponent_le ..)

theorem MassAt.gaps (h : MassAt α r M D) :
    ∃ B, PolynomiallyBounded B ∧ ∀ᶠ n in atTop, ∀ x, radiusCost n x < D n →
      Gap M n (width α n) r (B n) x (D n-1) := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with n hn
  obtain ⟨S,g,hg,hc,ht,hl,hm⟩ := hn
  exact fun _ hx => ⟨S,g,hg,hc,ht,hm,many_hard hl hx⟩

theorem MassAt.obstruction (h : MassAt α r M D) (ha : Base A) (hd : ¬ Fits A D) :
    Obstruction α r A M := by
  obtain ⟨B,hB,hb⟩ := h.gaps
  refine ⟨B,hB,?_⟩
  intro F hf
  by_contra! hh
  apply hd
  apply (ha.sum (ha.radius hf) hf).weaken
  filter_upwards [hb,hh] with n hn hu
  by_contra! hx
  exact hu ((hn (F n) (by omega)).mono (by omega))

end Coherent.Quotients.Fusion

end QGCT.Masking
