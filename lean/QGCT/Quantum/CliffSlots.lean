module

public import QGCT.Quantum.CliffSide

/-!
# The shortcut must feed the other terminal operand
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {g h q u v : Fin C.size} {p : Wire n C.size} {b : Bool} {Y : Finset (Fin C.size)}
    {S T : Finset (Fin n)} {e : ℕ} {U V L M : Finset (Fin C.size)} {r t : Fin C.size}
    {B : Finset (Fin C.size)} {W : Finset (Fin C.size)} {F : Finset (Fin C.size)}

open scoped Classical

namespace Elbow

variable (a : D.Elbow k P X Y T U V F v q u g h S b L M B W)

include a

lemma leaf_cap : L.card ≤ S.card := by
  let _ : Nonempty (Fin n) := ⟨a.present.choose⟩
  let _ : Nonempty (Wire n C.size) := ⟨.gate g⟩
  choose! φ hφ p hp using a.colors.value
  apply card_le_card_of_injOn φ (fun _ h => hφ _ h)
  intro r hr t ht e
  exact a.unique_leaf _ (a.colors.selected (hφ r hr)) _ (a.colors.leaves hr)
    _ (a.colors.leaves ht) (hp _ hr).left (e.symm ▸ (hp _ ht).left)

lemma leaf_slots : ∑ r ∈ M, (D.contacts U r).card ≤ S.card := by
  have hs : ∀ r ∈ M, (D.contacts U r).card ≤ (D.contacts L r).card := by
    intro r hr
    apply card_le_card
    intro t ht
    have he : r ∈ D.exits t := mem_filter.mpr
      ⟨(mem_sdiff.mp (a.middle (a.colors.sites hr))).1,(mem_filter.mp ht).2⟩
    exact mem_filter.mpr ⟨(mem_union.mp (a.prior_color hr he)).resolve_right
      (fun h => disjoint_left.mp a.disjoint (mem_filter.mp ht).1
        (a.colors.sites h)),(mem_filter.mp ht).2⟩
  apply (sum_le_sum hs).trans
  rw [← D.incidence L (a.colors.sites.trans (a.middle.trans sdiff_subset))]
  have h (r) (hr : r ∈ L) : (D.exits r ∩ M).card ≤ 1 := by
    obtain ⟨t,_,e⟩ := a.next (a.colors.leaves hr)
    exact (card_le_card inter_subset_left).trans (by rw [e,card_singleton])
  apply (sum_le_sum h).trans
  simpa using a.leaf_cap

lemma inner_slots : ∑ r ∈ M, (D.contacts V r).card ≤ 2 := by
  have hv : 1 < (D.contacts V v).card := one_lt_card.mpr
    ⟨_,mem_filter.mpr ⟨a.left,feeds a.e₁⟩,_,mem_filter.mpr ⟨a.right,feeds a.e₂⟩,a.ne⟩
  have he : ∑ r ∈ insert v M, (D.contacts V r).card ≤ 4 :=
    (sum_le_sum_of_subset (insert_subset a.last a.colors.sites)).trans a.four.le
  rw [sum_insert (mem_sdiff.mp a.terminal_color).2] at he
  omega

lemma sole : M = {u} := by
  have h := sum_congr (s₁ := M) (s₂ := M) rfl
    (fun r hr => a.filled r (a.colors.sites hr))
  rw [sum_add_distrib,sum_const,smul_eq_mul] at h
  have := a.leaf_slots
  have := a.inner_slots
  have := a.price_eq
  have hh : M.card ≤ 1 := by omega
  exact eq_singleton_iff_unique_mem.mpr ⟨a.right_color,
    fun _ h => card_le_one.mp hh _ h _ a.right_color⟩

lemma alone : u ∈ D.exits g := by
  obtain ⟨t,ht,he⟩ := a.next a.hg
  have he' : t ∈ D.exits g := he.symm ▸ mem_singleton_self _
  by_cases hm : t ∈ M
  · rw [a.sole] at hm
    exact (mem_singleton.mp hm) ▸ he'
  have hx (r) (hr : r ∈ V \ M) : r ∉ B ∪ (L ∪ M) := by
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hr
    exact notMem_union.mpr ⟨fun e => a.below_clear hv (a.fresh (a.colors.outer e)),
      notMem_union.mpr ⟨fun e => disjoint_right.mp a.disjoint hv (a.colors.leaves e),hn⟩⟩
  have hl := a.colors.limit a.present (by have := a.one_exit; have := a.price_eq;omega)
  have eq := card_le_one.mp hl _ (a.colors.cross (mem_union_left _ a.chosen) he'
    (hx _ (mem_sdiff.mpr ⟨ht,hm⟩))) _ (a.colors.cross
      (mem_union_right _ a.right_color) a.e₂ (hx _ a.terminal_color))
  subst t
  obtain ⟨_,hp⟩ := a.two (a.clear a.last).mass a.e₁ a.e₂ (fun e => a.ne (Wire.gate.inj e.symm))
  have hc := feeds he'
  rw [hp.deps] at hc
  simp only [mem_insert,mem_singleton,Wire.gate.injEq] at hc
  exact (disjoint_left.mp a.disjoint a.hg (hc.elim (fun e => e.symm ▸ a.left)
    (fun e => e.symm ▸ a.right))).elim

end Elbow

end QGCT.Quantum.Residual.Frame
