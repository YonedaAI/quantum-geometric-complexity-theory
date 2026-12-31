module

public import QGCT.Masking.QueryProfileScale

/-!
# Sharp preservation at every asymptotic budget above input size

The criterion is the same for Boolean circuit size and the singleton
maximum submodular price, for any fixed structural depth. It includes
polynomial, quasipolynomial and subexponential regimes.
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

theorem Transfer.retains (h : Transfer α U M) (ha : Base A) (hl : Fits A (load U))
    (r : ℕ) (hr : @R = @size ∨ @R = @batchSize) : Retains R α A r M := by
  obtain ⟨B,hB,hb⟩ := h.cap r
  intro f g hh
  have step (P Q : ℕ → ℕ)
      (he : ∀ n x y, PairBound (f n) (g n) x y → P n ≤ x → Q n ≤ y)
      (hp : Fits A P) : Fits A Q := by
    have hn : Fits A id := ha.poly (by fun_prop)
    apply (ha.apply (ha.sum (ha.sum hn hl) hp) hB).weaken
    filter_upwards [hb,hh] with n hu hv
    let x := n + load U n + P n
    exact he n x (B x) (hu x (by unfold x; omega) (by unfold x; omega) _ _ hv.1 hv.2)
      (Nat.le_add_left ..)
  rcases hr with rfl|rfl
  · exact ⟨step _ _ (fun _ _ _ h => h.2.2.1),step _ _ (fun _ _ _ h => h.1)⟩
  exact ⟨step _ _ (fun _ _ _ h => h.2.2.2),step _ _ (fun _ _ _ h => h.2.1)⟩

theorem Mass.witness (h : Mass α M D) (r : ℕ) :
    ∃ f g : Tables, PolynomiallyBounded (fun n => size (g n)) ∧
      (∀ᶠ n in atTop, Tree (width α n) r (g n) ∧ M n (f n) (g n)) ∧
      ∀ᶠ n in atTop, D n ≤ classExponent n (batchSize (f n)) := by
  obtain ⟨B,hB,hb⟩ := h
  let S (n : ℕ) (f g : BooleanFunction n) := size g ≤ B n ∧
    (Tree (width α n) r g ∧ M n f g) ∧ D n ≤ classExponent n (batchSize f)
  have hs : ∀ᶠ n in atTop, ∃ f g, S n f g := by
    filter_upwards [hb] with n hn
    obtain ⟨X,g,hg,hc,ht,hl,hh⟩ := hn
    obtain ⟨f,hf,hv⟩ := Noise.class_lower X hl
    exact ⟨f,g,hc,⟨ht r,hh _ hf _ hg⟩,hv⟩
  have hu (n) : ∃ f g, (∃ f g, S n f g) → S n f g := by
    by_cases hh : ∃ f g, S n f g
    · obtain ⟨f,g,hg⟩ := hh
      exact ⟨f,g,fun _ => hg⟩
    exact ⟨Noise.emptyTable _,Noise.emptyTable _,fun h => (hh h).elim⟩
  choose f g hv using hu
  have hw := hs.mono fun n hn => hv n hn
  exact ⟨f,g,hB.mono (hw.mono fun _ hn => hn.1),hw.mono fun _ hn => hn.2.1,
    hw.mono fun _ hn => hn.2.2⟩

theorem Lower.required (h : Lower α U M) (ha : 0 < α) (hl : α ≤ 1)
    (hA : Base A) (hr : Retains size α A r M ∨ Retains batchSize α A r M) :
    Fits A (load U) := by
  obtain ⟨D,hd,c,hc⟩ := h.packing ha hl
  obtain ⟨f,g,hg,hh,hf⟩ := hd.witness r
  have hp : Fits A (fun n => batchSize (f n)) := by
    rcases hr with hr|hr
    · exact ((hr f g hh).mpr (hA.poly hg)).price
    exact (hr f g hh).mpr (hA.poly hg).price
  have hn : Fits A id := hA.poly (by fun_prop)
  apply (hA.apply (hA.sum hn hp)
    (show PolynomiallyBounded (fun n => (289*(n+1)^3+2)^c) by fun_prop)).weaken
  filter_upwards [hc,hf] with n hu hv
  exact hu.trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (hv.trans (classExponent_le ..)) _) _)

theorem Profile.hierarchy (h : Profile α U M) (ha : 0 < α) (hl : α ≤ 1) (hA : Base A) (r : ℕ) :
    (Retains size α A r M ↔ Fits A (load U)) ∧
      (Retains batchSize α A r M ↔ Fits A (load U)) :=
  ⟨⟨fun hr => h.lower.required ha hl hA (.inl hr),
    fun hs => h.transfer.retains hA hs r (.inl rfl)⟩,
    ⟨fun hr => h.lower.required ha hl hA (.inr hr),
    fun hs => h.transfer.retains hA hs r (.inr rfl)⟩⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
