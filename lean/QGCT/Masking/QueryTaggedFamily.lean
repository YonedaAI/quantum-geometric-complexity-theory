module

public import QGCT.Masking.QueryTaggedHard

/-!
# A finite layer with simultaneous detection and support lower bounds

Within each set of 2m candidate edits, a single experiment detects
every m-subset. Outside a quantitatively bounded exceptional family, the
edited table is robustly hard and meets the arithmetic error and
support lower bounds simultaneously.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Tagged

variable {n d k c t m b : ℕ} {u v : BooleanFunction n}
    {A T E : Finset (BitString n)}

def edit (u v : BooleanFunction n) (E : Finset (BitString n)) :=
  table (flipSet u E) v

theorem edit_injective (u v : BooleanFunction n) : Function.Injective (edit u v) := by
  intro X Y he
  have hh : flipSet u X = flipSet u Y := by
    funext x
    simpa [edit,table] using congrFun he (push false (push false x))
  exact (Function.LeftInverse.injective (Table.difference_flip u)) hh

theorem edited_count (u v : BooleanFunction n) (E : Finset (BitString n)) :
    edits (edit u v E) (table u v) = 2*#E := by
  rw [edit,table_edits]
  exact congrArg (fun X => 2*#X) (Table.difference_flip u E)

theorem few_weak (F : Finset (Finset (BitString n))) (u v : BooleanFunction n) (s : ℕ) :
    #{E ∈ F | ¬ Expensive (edit u v E) s} ≤ (light (n+2) s).ncard := by
  rw [← card_image_of_injective _ (edit_injective u v),← Set.ncard_coe_finset]
  apply Set.ncard_mono
  intro f hf
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hf
  exact (mem_filter.mp hE).2

def Acceptable (f g : BooleanFunction (n+2)) (c d k m : ℕ) (s : ℕ) :=
  Expensive f s ∧ Controls f g c d (error n m d k c) ∧ Requires f g c d k m

structure Family (T : Finset (BitString n)) (u v : BooleanFunction n) (m c d t : ℕ)
    (b : ℕ) : Prop where
  cheap : size (table u v) ≤ price n d (t+1)
  uniform : ∀ W, #W = 2*m → Uniform W u v m c (support n c m)
  exceptional : ∃ B ⊆ T.powersetCard m, 2^t * #B ≤ #(T.powersetCard m) ∧
    ∀ E ∈ T.powersetCard m, E ∉ B →
      Acceptable (edit u v E) (table u v) c d (order n d (t+1)) m (level n b m)

theorem family (hn : 0 < n) (hc : 0 < c) (hd : 2*c ≤ d) (hm : 0 < m) (ht : 2^b*m ≤ #T)
    (ha : #A = 2*d+1) (h : SparseOffsets A)
    (hr : 4*c*(8*c)^2*m*Oscillation.mass n (width d) ^ c ≤ 2^n)
    (hl : 2*((bound n d (order n d (t+1)):ℝ)*root n) ≤ 2^n)
    (hcost : 2*(t+1+1002*(n+3)) ≤ b*m) :
    ∃ v, Family T (broadcast A v) v m c d t b := by
  let F := T.powersetCard m
  let k := order n d (t+1)
  have hd' : 0 < d := by omega
  obtain ⟨v,hv,hg,hh⟩ := reference hn hd' (t+1) F
  let u := broadcast A v
  have hu : 2*c ≤ width d := hd.trans (Nat.le_mul_of_pos_right d (by omega))
  let s := level n b m
  have hw := light_rare (ht.trans ((card_le_univ T).trans_eq (rows n))) hcost
  refine ⟨v,reference_size ha hv,fun _ ht' => detector hc hm ht' hg hu hr
    (Nat.le_pow_clog (by decide) _) u,?_⟩
  let X := F.filter (fun E => ¬ Expensive (edit u v E) s)
  let Y := F.filter (fun E => ¬ Satisfies v d k E)
  have hx : 2^(t+1) * #X ≤ #F := by
    apply ((Nat.mul_le_mul_left _ (few_weak F u v s)).trans hw).trans
    rw [show #F = (#T).choose m by exact card_powersetCard m T]
    rw [pow_mul]
    exact blocks_choose (by positivity) ht
  have hy : 2^(t+1)*#Y ≤ #F := hh
  refine ⟨X ∪ Y,union_subset (filter_subset ..) (filter_subset ..),?_,fun E hE he => ?_⟩
  · apply (Nat.mul_le_mul_left _ (card_union_le X Y)).trans
    rw [pow_succ',mul_assoc] at hx hy
    change _ ≤ #F
    rw [mul_add]
    omega
  have hs : Expensive (edit u v E) s := by
    by_contra h'
    exact he (mem_union_left Y (mem_filter.mpr ⟨hE,h'⟩))
  have hs' : Satisfies v d k E := by
    by_contra h'
    exact he (mem_union_right X (mem_filter.mpr ⟨hE,h'⟩))
  have hp := controls ha h hs' hg hc hl
  rw [(mem_powersetCard.mp hE).2] at hp
  exact ⟨hs,hp,hp.lower hc hm⟩

theorem Family.large (hf : Family T u v m c d t b) (ht : 0 < t) (hT : 2*m ≤ #T) :
    ∃ Y ⊆ T.powersetCard m, 2^m ≤ 2 * #Y ∧
      ∀ E ∈ Y, Acceptable (edit u v E) (table u v) c d (order n d (t+1)) m (level n b m) := by
  obtain ⟨B,hB,hh,he⟩ := hf.exceptional
  refine ⟨T.powersetCard m \ B,sdiff_subset,?_,fun E hE =>
    he _ (mem_sdiff.mp hE).1 (mem_sdiff.mp hE).2⟩
  have hc : 2^m ≤ #(T.powersetCard m) := by
    rw [card_powersetCard]
    exact blocks_choose (by decide) hT
  have hu := (Nat.mul_le_mul_right #B
    (show 2 ≤ 2^t by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ht)).trans hh
  rw [card_sdiff_of_subset hB]
  omega

end Coherent.Tagged

end QGCT.Masking
