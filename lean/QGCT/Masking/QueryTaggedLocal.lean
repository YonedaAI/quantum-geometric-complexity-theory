module

public import QGCT.Masking.QueryTaggedFamily

/-!
# Averaging the same exceptional fraction over smaller layers

For all but a fraction 2^(-s) of the candidate envelopes, the
exceptional m-subsets have fraction at most 2^(-t), provided that
the global exceptional fraction was at most 2^(-s-t).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Tagged

def Almost {X : Type*} (F : Finset X) (t : ℕ) (P : X → Prop) : Prop :=
  2^t * #{x ∈ F | ¬ P x} ≤ #F

namespace Almost

variable {X : Type*} {F : Finset X} {P : X → Prop} {t s m r : ℕ}

theorem mono (h : Almost F t P) {Q : X → Prop} (hh : ∀ x ∈ F, P x → Q x) :
    Almost F t Q := by
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,fun hp => hn (hh x hx hp)⟩

theorem exists_mem (h : Almost F t P) (ht : 0 < t) (hf : F.Nonempty) : ∃ x ∈ F, P x := by
  by_contra! he
  have hu : F.filter (fun x => ¬ P x) = F := filter_true_of_mem he
  unfold Almost at h
  rw [hu] at h
  exact (lt_mul_of_one_lt_left hf.card_pos
    (one_lt_pow₀ (by decide : 1 < 2) ht.ne')).not_ge h

variable [DecidableEq X] {R : Finset X} {B : Finset (Finset X)}

theorem edges (hb : B ⊆ R.powersetCard m) (hm : m ≤ r) :
    ∑ W ∈ R.powersetCard r, #{E ∈ B | E ⊆ W} = #B * (#R-m).choose (r-m) := by
  have he (W : Finset X) : #{E ∈ B | E ⊆ W} = ∑ E ∈ B, if E ⊆ W then 1 else (0:ℕ) := by simp
  simp only [he]
  rw [sum_comm]
  apply Eq.trans (sum_congr (s₁ := B) (s₂ := B) (g := fun _ => (#R-m).choose (r-m)) rfl ?_)
  · simp
  intro E hE
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hb hE)
  rw [sum_boole,Nat.cast_id,card_filter_powersetCard_subset _ _ _ hs (hc.trans_le hm),hc]

theorem filter_eq (P : Finset X → Prop) [DecidablePred P] (m : ℕ) (W : Finset X) (hw : W ⊆ R) :
    ((R.powersetCard m).filter P).filter (· ⊆ W) = (W.powersetCard m).filter P := by
  ext E
  simp only [mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,fun h => ⟨⟨⟨h.1.1.trans hw,h.1.2⟩,h.2⟩,h.1.1⟩⟩

theorem edges_filter (P : Finset X → Prop) [DecidablePred P] (R : Finset X) (hm : m ≤ r) :
    ∑ W ∈ R.powersetCard r, #{E ∈ W.powersetCard m | P E} =
      #{E ∈ R.powersetCard m | P E} * (#R-m).choose (r-m) := by
  rw [← edges (filter_subset ..) hm]
  exact sum_congr rfl fun W hW => congrArg card
    (filter_eq P m W (mem_powersetCard.mp hW).1).symm

theorem restrict {P : Finset X → Prop} (h : Almost (R.powersetCard m) (s+t) P)
    (hm : m ≤ r) : Almost (R.powersetCard r) s (fun W => Almost (W.powersetCard m) t P) := by
  let W := R.powersetCard r
  let e := fun w : Finset X => #{E ∈ w.powersetCard m | ¬ P E}
  have he : 2^(s+t) * (∑ w ∈ W, e w) ≤ #W * r.choose m := by
    have hh : #(R.powersetCard m) * (#R-m).choose (r-m) = #W * r.choose m := by
      have ht := edges_filter (fun _ => True) R hm
      simp only [filter_true] at ht
      rw [← ht]
      have hp : #W * r.choose m = ∑ _ ∈ W, r.choose m := by simp
      rw [hp]
      exact sum_congr rfl fun w hw => by rw [card_powersetCard,(mem_powersetCard.mp hw).2]
    unfold e W
    rw [edges_filter (fun E => ¬P E) R hm,← mul_assoc]
    exact (Nat.mul_le_mul_right _ h).trans_eq hh
  let C := W.filter fun w => ¬ Almost (w.powersetCard m) t P
  have hc (w) (hw : w ∈ C) : r.choose m ≤ 2^t * e w := by
    obtain ⟨hu,hv⟩ := mem_filter.mp hw
    unfold Almost at hv
    rw [card_powersetCard,(mem_powersetCard.mp hu).2] at hv
    exact (lt_of_not_ge hv).le
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hm)
  change 2^s * #C * r.choose m ≤ #W * r.choose m
  rw [mul_assoc]
  apply le_trans _ he
  rw [pow_add,mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.mul_le_mul_left (2^t) (sum_le_sum_of_subset (show C ⊆ W from filter_subset ..)))
  rw [mul_sum]
  exact le_trans (le_of_eq (by simp)) (sum_le_sum hc)

end Almost

variable {n m b c d t s : ℕ} {T : Finset (BitString n)} {u v : BooleanFunction n}

theorem Family.almost (hf : Family T u v m c d t b) :
    Almost (T.powersetCard m) t (fun E =>
      Acceptable (edit u v E) (table u v) c d (order n d (t+1)) m (level n b m)) := by
  obtain ⟨B,_,hh,he⟩ := hf.exceptional
  apply le_trans _ hh
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro E hE
  obtain ⟨hE,hn⟩ := mem_filter.mp hE
  exact by_contradiction fun h => hn (he E hE h)

theorem Family.local (hf : Family T u v m c d (s+t) b) :
    Almost (T.powersetCard (2*m)) s (fun W => Almost (W.powersetCard m) t (fun E =>
      Acceptable (edit u v E) (table u v) c d (order n d (s+t+1)) m (level n b m))) :=
  hf.almost.restrict (by omega)

end Coherent.Tagged

end QGCT.Masking
