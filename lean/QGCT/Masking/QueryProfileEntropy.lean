module

public import QGCT.Masking.QueryProfileJoint

/-!
# The same threshold for fibre size and pairwise packing

A polynomial allowance on the reference is enough for necessity.
Sufficiency allows a reference that is polynomial in the chosen base.
Thus both the anchored and pairwise counts give the cost threshold.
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

def fibre (M : Magnitude.Tests) (n : ℕ) (g : BooleanFunction n) := {f | M n f g}

def Entropy (α : ℝ) (r : ℕ) (A : ℕ → ℕ) (M : Magnitude.Tests) :=
  ∀ B, Fits A B → ∃ H, Fits A H ∧ ∀ᶠ n in atTop, ∀ g,
    Tree (width α n) r g → size g ≤ B n → (fibre M n g).ncard ≤ 2^(H n)

def Packing (α : ℝ) (A : ℕ → ℕ) (M : Magnitude.Tests) :=
  ∀ D, Mass α M D → Fits A D

theorem Transfer.fibres (h : Transfer α U M) (r : ℕ) :
    ∃ B, PolynomiallyBounded B ∧ ∀ᶠ n in atTop, ∀ x, n ≤ x → load U n ≤ x →
      ∀ g, Tree (width α n) r g → size g ≤ x → (fibre M n g).ncard ≤ 2^(B x) := by
  obtain ⟨B,hB,hb⟩ := h.cap r
  refine ⟨fun x => 289*(x+B x+1)^3,by fun_prop,?_⟩
  filter_upwards [hb] with n hn
  intro x hx he g hg hs
  let S := {u : BooleanFunction n | Batch.maximumPrice {u} ≤ (B x:ℝ)}
  have hu : fibre M n g ⊆ S := by
    intro f hf
    exact Nat.ceil_le.mp ((hn x hx he f g hg hf).2.1
      ((Nat.ceil_le.mpr (maximum_complexity g)).trans hs))
  apply (Set.ncard_mono hu).trans
  have hh : S.ncard ≤ 2^classExponent n (B x) := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact class_card n _
  apply hh.trans
  exact Nat.pow_le_pow_right (by decide) ((classExponent_le ..).trans (by gcongr))

theorem Transfer.entropy (h : Transfer α U M) (ha : Base A) (hl : Fits A (load U))
    (r : ℕ) : Entropy α r A M := by
  obtain ⟨P,hP,hp⟩ := h.fibres r
  intro B hB
  have hn : Fits A id := ha.poly (by fun_prop)
  refine ⟨_,ha.apply (ha.sum (ha.sum hn hl) hB) hP,?_⟩
  filter_upwards [hp] with n hh
  intro g hg hs
  exact hh (n+load U n+B n) (by omega) (by omega) g hg (by omega)

theorem Entropy.packing (h : Entropy α r A M) (ha : Base A) : Packing α A M := by
  rintro D ⟨B,hB,hb⟩
  obtain ⟨H,hH,hh⟩ := h B (ha.poly hB)
  apply hH.weaken
  filter_upwards [hb,hh] with n hn hu
  obtain ⟨X,g,hg,hc,ht,hl,hm⟩ := hn
  have hs : X ⊆ fibre M n g := fun _ hf => hm _ hf _ hg
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hl.trans ((Set.ncard_mono hs).trans (hu g (ht r) hc)))

theorem Lower.packing_required (h : Lower α U M) (ha : 0 < α) (hl : α ≤ 1)
    (hA : Base A) (hp : Packing α A M) : Fits A (load U) := by
  obtain ⟨D,hd,c,hc⟩ := h.packing ha hl
  exact (hA.apply (hp D hd) (show PolynomiallyBounded (fun n => (n+2)^c) by fun_prop)).weaken hc

theorem Profile.entropy (h : Profile α U M) (ha : 0 < α) (hl : α ≤ 1) (hA : Base A) (r : ℕ) :
    (Entropy α r A M ↔ Fits A (load U)) ∧ (Packing α A M ↔ Fits A (load U)) := by
  have hu := h.lower.packing_required ha hl hA
  have hs := fun he => h.transfer.entropy hA he r
  exact ⟨⟨fun he => hu (he.packing hA),hs⟩,⟨hu,fun he => (hs he).packing hA⟩⟩

end Coherent.Quotients.Fusion

end QGCT.Masking
