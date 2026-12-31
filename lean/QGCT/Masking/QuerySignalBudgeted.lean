module

public import QGCT.Masking.QuerySignalAllowance

/-!
# Polynomial transfers with a general width-dependent budget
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

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

def Budgeted (α : ℝ) (r : ℕ) (M : Magnitude.Tests) (F : ℕ → ℕ) :=
  ∃ B, PolynomiallyBounded B ∧ ∀ᶠ n in atTop, ∀ x, n ≤ x → F n ≤ x →
    ∀ f g, Tree (width α n) r g → M n f g → PairBound f g x (B x)

theorem Budgeted.retains (h : Budgeted α r M F) (ha : Base A) (hl : Fits A F)
    (hr : @R = @size ∨ @R = @batchSize) : Retains R α A r M := by
  obtain ⟨B,hB,hb⟩ := h
  intro f g hh
  have step (P Q : ℕ → ℕ)
      (he : ∀ n x y, PairBound (f n) (g n) x y → P n ≤ x → Q n ≤ y)
      (hp : Fits A P) : Fits A Q := by
    have hn : Fits A id := ha.poly (by fun_prop)
    apply (ha.apply (ha.sum (ha.sum hn hl) hp) hB).weaken
    filter_upwards [hb,hh] with n hu hv
    let x := n + F n + P n
    exact he n x (B x) (hu x (by unfold x; omega) (by unfold x; omega) _ _ hv.1 hv.2)
      (Nat.le_add_left ..)
  rcases hr with rfl|rfl
  · exact ⟨step _ _ (fun _ _ _ h => h.2.2.1),step _ _ (fun _ _ _ h => h.1)⟩
  exact ⟨step _ _ (fun _ _ _ h => h.2.2.2),step _ _ (fun _ _ _ h => h.2.1)⟩

theorem Budgeted.entropy (h : Budgeted α r M F) (ha : Base A) (hl : Fits A F) :
    Entropy α r A M := by
  obtain ⟨B,hB,hb⟩ := h
  intro D hD
  have hn : Fits A id := ha.poly (by fun_prop)
  refine ⟨_,ha.apply (ha.sum (ha.sum hn hl) hD) (show PolynomiallyBounded
    (fun x => 289*(x+B x+1)^3) by fun_prop),?_⟩
  filter_upwards [hb] with n hu
  intro g hg hs
  let x := n + F n + D n
  have hx : n ≤ x := by unfold x; omega
  have he : F n ≤ x := by unfold x; omega
  have hc : size g ≤ x := hs.trans (Nat.le_add_left ..)
  let S := {u : BooleanFunction n | Batch.maximumPrice {u} ≤ (B x:ℝ)}
  have hh : fibre M n g ⊆ S := fun f hf => Nat.ceil_le.mp ((hu x hx he f g hg hf).2.1
    ((Nat.ceil_le.mpr (maximum_complexity g)).trans hc))
  apply (Set.ncard_mono hh).trans
  have hi : S.ncard ≤ 2^classExponent n (B x) := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact class_card n _
  apply hi.trans
  change _ ≤ 2^(289*(x+B x+1)^3)
  exact Nat.pow_le_pow_right (by decide) ((classExponent_le ..).trans (by gcongr))

theorem Budgeted.classify (h : Budgeted α r M F) (ha : Base A)
    (hp : PackingAt α r A M → Fits A F) :
    DepthClassification α A r M (Fits A F) := by
  refine ⟨⟨fun ht => hp (depth_of_retains ha (.inl ht)),fun hf => h.retains ha hf (.inl rfl)⟩,
    ⟨fun ht => hp (depth_of_retains ha (.inr ht)),fun hf => h.retains ha hf (.inr rfl)⟩,
    ⟨fun ht => hp (ht.at_depth ha),h.entropy ha⟩,
    ⟨hp,fun hf => (h.entropy ha hf).at_depth ha⟩,
    ⟨fun ho hf => (h.entropy ha hf).no_gaps ha ho,?_⟩⟩
  intro hn
  have hh := mt hp hn
  unfold PackingAt at hh
  push Not at hh
  obtain ⟨D,hd,ht⟩ := hh
  exact hd.obstruction ha ht

end Coherent.Quotients.Fusion

end QGCT.Masking
