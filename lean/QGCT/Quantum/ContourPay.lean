module

public import QGCT.Quantum.ContourForward

/-!
# The direct exit bound with arbitrary return multiplicity
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k P e : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R E N : Finset (Fin n)}

open scoped Classical


variable {α : BitString n → Prop}

lemma Regular.exit_count (a : D.Regular k P X Y) (hh : H ⊆ D.frontline k X Y) :
    H.card ≤ 2*(H.biUnion D.exits).card ∧ (H.biUnion D.exits).card ≤ H.card := by
  have hs : H ⊆ (H.biUnion D.exits).biUnion (D.contacts H) := by
    intro g hg
    obtain ⟨q,hq⟩ := a.exit (safe_front (hh hg)).clear
    exact mem_biUnion.mpr ⟨q,mem_biUnion.mpr ⟨_,hg,hq⟩,mem_filter.mpr ⟨hg,feeds hq⟩⟩
  have h (g) (hg : g ∈ H) : (D.exits g).card ≤ 1 := by
    obtain ⟨_,hi,_,ht⟩ := front (hh hg)
    obtain ⟨q,hq⟩ := a.exit (safe_front (hh hg)).clear
    rw [a.only_exit hi ht hq,card_singleton]
  exact ⟨(card_le_card hs).trans ((Scope.Masking.Anchors.union_cost
    (fun q _ => D.contacts_size H q)).trans_eq (Nat.mul_comm _ _)),
    (Scope.Masking.Anchors.union_cost h).trans_eq (Nat.mul_one _)⟩

namespace FullBasin

variable (a : D.FullBasin k P X Y T U V F) (r : D.Readers k X Y)
include a

lemma paid_clear (hg : g ∈ D.marks T ∪ V) : D.Clear Y g :=
  (mem_union.mp hg).elim (fun h => (safe_front (marked_front a.targets h)).clear) a.clear

theorem forward (h : D.NoTrial k K e X Y) (hb : D.Bound K) (he : 5*T.card ≤ e) :
    (gain D F T).card ≤ T.card := by
  by_contra! hn
  obtain ⟨B,hB,h₁⟩ := exists_subset_card_eq (show T.card + 1 ≤ (gain D F T).card from hn)
  let W := D.marks T ∪ V
  let H := W ∪ B
  have ht : Disjoint (D.marks T) V := disjoint_left.mpr fun _ h he =>
    a.below_clear he (marked_front a.targets h)
  have hu : Disjoint W B := a.separate_gain.symm.mono_right hB
  have hd : H.card = 4*T.card := by
    rw [show H = W ∪ B from rfl,card_union_of_disjoint hu,h₁,
      show W = D.marks T ∪ V from rfl,card_union_of_disjoint ht,a.raw_count a.targets]
    have := a.width
    have := a.total
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by rw [a.total,a.width];omega)
  obtain ⟨r⟩ := a.index
  obtain ⟨z,hz⟩ := r.assign (a.distinct r)
  have ha : D.marker i ∈ H := mem_union_left _ (mem_union_left _
    (mem_biUnion.mpr ⟨i,hi,a.earliest (a.targets hi)⟩))
  have hc (g) (hg : g ∈ H) : D.Clear Y g := (mem_union.mp hg).elim (fun h =>
    a.paid_clear h) (fun h => a.clear_gain (hB h))
  have hs := h.credit (U:=∅) (H:=H) a.toRegular hb le_rfl a.targets hi z ha hc
    (by simp) (by omega) (by simp;omega) (by omega) (fun g hg =>
      a.forward_at r (LabTest.present D i T T ∅ H z) subset_union_left
        (fun _ h => h.2.2) hz hg (union_subset_union le_rfl hB hg))
  omega

/-- A pair of returning readers costs at least one fresh payment in the
forward assignment. This estimate has no depth-dependent constant. -/
theorem boundary (h : D.NoTrial k K e X Y) (hb : D.Bound K) (he : 5*T.card ≤ e) :
    2*F.card + (D.exteriorPairs k X Y T V).card ≤ 3*T.card := by
  have hf := a.forward h hb he
  have hd : Disjoint (F \ D.marks T) ((F ∩ D.marks T).biUnion D.exits) := by
    apply disjoint_left.mpr
    intro g hg hh
    obtain ⟨q,hq,he⟩ := mem_biUnion.mp hh
    exact (mem_sdiff.mp (mem_sdiff.mp (a.gate_out (mem_inter.mp hq).1 he)).1).2
      (a.fresh (mem_sdiff.mp hg).1)
  rw [gain,card_union_of_disjoint hd] at hf
  have := (a.exit_count (show F ∩ D.marks T ⊆ D.frontline k X Y from
    inter_subset_left.trans a.fresh)).1
  have := a.returns
  have := card_sdiff_add_card_inter F (D.marks T)
  omega

end FullBasin

end QGCT.Quantum.Residual.Frame
