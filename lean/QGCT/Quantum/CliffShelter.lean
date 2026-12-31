module

public import QGCT.Quantum.CliffNear

/-!
# Exact payment forces a closed monochromatic region
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ} {U V L M : Finset (Fin C.size)}
    {B : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Shade

variable (a : D.Shade k P X Y T U V F S b L M B)

include a

lemma closes_at_cost
    (hp : D.paid (8*P) Y S b ⊆ D.marks S ∪ B ∪ M) (hg : g ∈ L ∪ M) :
    D.exits g ⊆ B ∪ (L ∪ M) := by
  intro q hq
  by_contra hn
  have h := (mem_sdiff.mp (a.cross hg hq hn)).1
  exact (mem_sdiff.mp h).2 (hp (mem_sdiff.mp h).1)

lemma unique_at_cost (hp : D.paid (8*P) Y S b ⊆ D.marks S ∪ B ∪ M) :
    ¬D.Repeated k X Y B := by
  have he : (distant D P Y S b U V M B).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro q h
    have h := (mem_filter.mp h).1
    exact (mem_sdiff.mp h).2 (hp (mem_sdiff.mp h).1)
  exact a.distinct_color (fun _ hg => a.opposite he hg)

lemma exclusive (h : (B ∩ D.marks S).card = 0) : Six.exclusive D T (L ∪ M) B := by
  intro i hi g hg he q hq hq'
  have hu := (mem_union.mp hg).resolve_right fun hm => a.below_clear (a.sites hm)
    (marked_front a.targets (mem_biUnion.mpr ⟨_,hi,he⟩))
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp (a.reads hu)
  have eq := independent.single a.toRegular.independent (a.targets hi) (a.selected hj) he hj'
  have hh : q ∈ B ∩ D.marks S := mem_inter.mpr ⟨hq,mem_biUnion.mpr ⟨_,hj,eq ▸ hq'⟩⟩
  exact (card_pos.mpr ⟨_,hh⟩).ne' h

lemma enough_slots (hc : ∀ g ∈ L ∪ M, D.exits g ⊆ B ∪ (L ∪ M)) :
    L.card ≤ 2*M.card := by
  have sub (g) (hg : g ∈ L) : D.exits g ⊆ M := by
    intro q hq
    have hn := a.below_clear (a.users _ (a.leaves hg) hq)
    have h := (mem_union.mp (hc _ (mem_union_left _ hg) hq)).resolve_left
      fun e => hn (a.fresh (a.outer e))
    exact (mem_union.mp h).resolve_left fun e => hn (a.direct (a.leaves e))
  have h₁ (g) (hg : g ∈ L) : (D.exits g ∩ M).card = 1 := by
    obtain ⟨q,_,he⟩ := a.next (a.leaves hg)
    rw [inter_eq_left.mpr (sub _ hg),he,card_singleton]
  have h₂ (g) (_ : g ∈ M) : (D.contacts L g).card ≤ 2 := by
    have := D.sum_contacts g (disjoint_empty_right L)
    omega
  have h := sum_le_sum h₂
  rw [← D.incidence L (a.sites.trans (a.middle.trans sdiff_subset)),
    sum_congr rfl h₁,sum_const,sum_const,smul_eq_mul,mul_one,smul_eq_mul,mul_comm M.card] at h
  exact h

lemma boundary_nonempty (he : S.Nonempty)
    (hc : ∀ g ∈ L ∪ M, D.exits g ⊆ B ∪ (L ∪ M)) : B.Nonempty := by
  have hL : L.Nonempty := card_pos.mp ((card_pos.mpr he).trans_le a.card_bound)
  obtain ⟨v,hv,hm⟩ := exists_max_image (L ∪ M) id (hL.mono subset_union_left)
  have hw : L ∪ M ⊆ U ∪ V := union_subset_union a.leaves a.sites
  obtain ⟨q,hq⟩ := a.exit (a.internal_clear (hw hv))
  exact ⟨_,(mem_union.mp (hc _ hv hq)).resolve_right fun h => (exit_lt hq).not_ge (hm _ h)⟩

end Shade

end QGCT.Quantum.Residual.Frame
