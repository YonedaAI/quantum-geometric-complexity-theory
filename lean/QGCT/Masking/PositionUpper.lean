module

public import QGCT.Masking.PositionSeparation
public import QGCT.Masking.PositionBuckets

/-!
# Finite position budgets that suffice for exact majority transfer

Use one family of extended anchors and another family covering every
short tuple. In the first branch a single translate works. In the
second, agreement of order 2(k+1) suffices after conditioning on a
derivative supported on at most B^(2k) translations.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Conditioned

namespace Positions

variable {n h k B : ℕ} {F : Family n} {f g : BooleanFunction n}

/-- The comparison class may be taken to be the singleton containing g. -/
def Reconstructs (B : ℕ) (F : Family n) : Prop :=
  ∀ f g, Profiles F f g → ∀ H : BooleanFunction n → Prop, H g →
    ∃ v : Fin (Game.samples B n) → Candidate H, majority (fun i => vote (v i)) = f

theorem Reconstructs.size_le (h : Reconstructs B F) (hp : Profiles F f g) :
    size f ≤ reconstruction n B (size g) := by
  obtain ⟨v,rfl⟩ := h _ _ hp (Small (size g)) le_rfl
  exact ensemble_bound v

theorem Reconstructs.price_le (h : Reconstructs B F) (hp : Profiles F f g) :
    batchSize f ≤ reconstruction n B (batchSize g) := by
  obtain ⟨v,rfl⟩ := h _ _ hp (Cheap (batchSize g)) (Nat.le_ceil _)
  exact Nat.ceil_le.mpr (batch_ensemble v)

theorem singleton_condition (h : IsTranslate f g) (k : ℕ) :
    ∃ a, Equal f g {origin n} {a} (2*k) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a,fun xs => by simp [entry]⟩

theorem reconstructs_union {F G : Family n}
    (hB : 0 < B) (hk : 0 < k) (hr : 2^h ≤ B^(2*k))
    (ha : ∀ f g, Profiles F f g → IsTranslate f g ∨
      ∃ u v, (changes g u v).Nonempty ∧ (changes g u v).card < 2^h)
    (hb : ∀ xs : Fin (2*(k+1)) → BitString n, ∃ D ∈ G, ∀ i, xs i ∈ D) :
    Reconstructs B (F ∪ G) := by
  intro f g hp H hg
  rcases ha f g (hp.mono subset_union_left) with he|⟨u,v,ht,hs⟩
  · obtain ⟨a,hh⟩ := singleton_condition he k
    exact hh.majority (mem_singleton_self _) (singleton_nonempty _) hB hk
      (by rw [card_singleton]; exact pow_pos hB _) hg
  have hm : EvenAgreement f g (k+1) := by
    intro xs
    obtain ⟨D,hd,hx⟩ := hb xs
    exact (hp D (mem_union_right _ hd)).moment_eq _ hx
  obtain ⟨S,T,he,hS,hT,hc⟩ := condition_on_change hm ht
  exact he.majority hS hT hB hk (hc.le.trans (hs.le.trans hr)) hg

theorem universal_family (hh : h ≤ n) (hB : 0 < B) (hk : 0 < k) (hr : 2^h ≤ B^(2*k)) :
    ∃ F : Family n, F.card ≤ (2^n+1)*2^n + 2^(h*(2*(k+1))) ∧
      (∀ D ∈ F, D.card ≤ max (2^(n-h)*(2*n+1)+1) (2*(k+1)*2^(n-h))) ∧
      Reconstructs B F := by
  obtain ⟨F,hf,hF,ha⟩ := universal_anchors hh
  obtain ⟨G,hg,hG,hb⟩ := universal_buckets hh (2*(k+1))
  refine ⟨F ∪ G,(card_union_le _ _).trans (Nat.add_le_add hf hg),?_,
    reconstructs_union hB hk hr ha hb⟩
  intro D hd
  rcases mem_union.mp hd with h|h
  · exact (hF D h).trans (le_max_left _ _)
  exact (hG D h).trans (le_max_right _ _)

end Positions

end QGCT.Masking
