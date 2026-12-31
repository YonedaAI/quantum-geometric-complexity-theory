module

public import QGCT.Masking.QuerySignalFixed

/-!
# Full cost and ambiguity classification after one certified observation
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

theorem Entropy.no_gaps (h : Entropy α r A M) (ha : Base A) : ¬ Obstruction α r A M := by
  rintro ⟨B,hB,hb⟩
  obtain ⟨H,hH,hh⟩ := h B (ha.poly hB)
  have hu := ha.apply hH (show PolynomiallyBounded (fun n => n+1) by fun_prop)
  obtain ⟨n,⟨X,g,hg,hc,ht,hm,hs⟩,hn⟩ := ((hb _ hu).and_eventually hh).exists
  have he : X ⊆ fibre M n g := fun f hf => hm f hf g hg
  have hv := hs.trans ((Set.ncard_mono (Set.sep_subset ..)).trans
    ((Set.ncard_mono he).trans (hn g ht hc)))
  exact (Nat.not_succ_le_self _) ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hv)

theorem Witness.retains (h : Witness r M) (hR : Retains R α A r (pair (Fusion.certified α) M)) :
    Retains R α A r M := by
  intro f g hh
  apply hR f g
  filter_upwards [hh,h.certified α] with n hn hu
  exact ⟨hn.1,hu _ _ hn.1 hn.2,hn.2⟩

theorem Witness.entropy (h : Witness r M) (hE : Entropy α r A (pair (Fusion.certified α) M)) :
    Entropy α r A M := by
  intro B hB
  obtain ⟨H,hH,hh⟩ := hE B hB
  refine ⟨H,hH,?_⟩
  filter_upwards [hh,h.certified α] with n hn hu
  intro g hg hc
  apply le_trans _ (hn g hg hc)
  exact Set.ncard_mono (fun f hf => ⟨hu f g hg hf,hf⟩)

theorem Conditional.classify (h : Conditional α U M) (ha : 0 < α) (hl : α ≤ 1)
    (hA : Base A) (hw : Witness r M) :
    Classification α A r M (Fits A (load U)) := by
  have ht := h.certified.classify ha hl hA r
  have he (hp : Fits A (load U)) := hw.entropy (ht.entropy.mpr hp)
  exact ⟨⟨fun hr => h.lower.required ha hl hA (.inl hr),
      fun hp => hw.retains (ht.gates.mpr hp)⟩,
    ⟨fun hr => h.lower.required ha hl hA (.inr hr),
      fun hp => hw.retains (ht.prices.mpr hp)⟩,
    ⟨fun hr => h.lower.packing_required ha hl hA (hr.packing hA),he⟩,
    ⟨h.lower.packing_required ha hl hA,fun hp => (he hp).packing hA⟩,
    ⟨fun ho hp => (he hp).no_gaps hA ho,fun hf => h.lower.obstruction ha hl hA hf r⟩⟩

theorem Conditional.assisted (h : Conditional α U M) (ha : 0 < α) (hl : α ≤ 1)
    (hA : Base A) (hc : Profile α (fun _ => ∅) C) (hw : Witness r C) :
    Classification α A r (pair C M) (Fits A (load U)) := by
  have hv : Joint.union (fun _ => ∅) U = U := by ext; simp [Joint.union]
  have hu := hc.conditional.union h
  rw [hv] at hu
  exact hu.classify ha hl hA (hw.weaken fun _ _ _ hh => hh.1)

end Coherent.Quotients.Fusion

end QGCT.Masking
