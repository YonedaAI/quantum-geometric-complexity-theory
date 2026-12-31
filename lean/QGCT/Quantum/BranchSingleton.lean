module

public import QGCT.Quantum.BranchPack

/-!
# Each protected input survives with one distinct reader
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x z : BitString n}
    {g h v : Fin C.size} {w : Wire n C.size} {b : Bool} {Y Z H : Finset (Fin C.size)}
    {T : Finset (Fin n)} {e : ℕ} {f : Form (Wire n C.size)} {V L : Finset (Fin C.size)}

open scoped Classical

lemma Change.expense_eq {R Q : Fin C.size → Finset (Fin n)}
    {f : Fin C.size → Form (Wire n C.size)}
    (a : D.Change P X Y Z H z R Q f) (w : Wire n C.size) :
    a.apply.expense w = D.expense w := by
  have he : a.apply.sources = D.sources := by
    funext v
    cases v with
    | input => rfl
    | gate g =>
      by_cases hg : g ∈ D.live
      · change (if g ∈ D.live then {Wire.gate g} else a.apply.cause g) = _
        rw [ite_eq_left hg,sources,ite_eq_left hg]
      have hn : g ∉ Y \ Z := fun h => hg (D.mass_live (a.charged (mem_sdiff.mp h).1))
      change (if g ∈ D.live then {Wire.gate g} else
        if g ∈ Y \ Z then (f g).deps else D.cause g) = _
      rw [ite_eq_right hg,ite_eq_right hn,sources,ite_eq_right hg]
  unfold expense slots
  rw [he]

namespace Cluster

variable (a : D.Cluster k P X T Y V z)

include a

lemma activate :
    ∃ R Q f, (D.retire X z).Change (2*P+1) ∅ Y ∅ Y z R Q f ∧
      ∀ g ∈ Y, ∀ i ∈ T, Wire.input i ∉ (f g).deps := by
  let _ : Nonempty (Form (Wire n C.size)) := ⟨.pass (.fixed false)⟩
  choose! R Q f hu using a.edits
  let L := D.retire X z
  have hv (g) (hg : g ∈ Y \ ∅) :
      L.Edit (2*P+1) ∅ Y ∅ Y z g (R g ∪ Q g) ∅ (f g) := by
    obtain ⟨hr,hc,hq,ht,ho,hl,hp,hf⟩ := (hu _ (mem_sdiff.mp hg).1).1
    obtain ⟨hs,he⟩ := retire_pins (z:=z) a.active hr hq
    exact ⟨hs,(card_union_le _ _).trans (by omega),le_rfl,by simp,ho,hl,hp,
      fun x px h _ => hf x px (he x h).1 (he x h).2⟩
  have hb : L.Batch (2*P+1) ∅ Y ∅ Y z := by
    exact ⟨empty_subset _,a.charge,empty_subset _,le_rfl,by simp,by omega,notMem_empty _,
      by simp,fun g hg => ⟨_,_,_,hv g hg⟩⟩
  exact ⟨_,_,_,⟨hb,hv⟩,fun g hg => (hu _ hg).2.2⟩

theorem install (ho : D.standard) (ha : D.aligned) (hb : D.bounded P)
    (hp : D.Bound P) (ht : 2 ≤ P) (hK : 12*(2*P+1)+2 ≤ K) :
    ∃ E : Frame C A π, E.standard ∧ E.aligned ∧ E.bounded K ∧ E.Bound K ∧
      E.active ⊆ D.active ∧ E.active.card + T.card = D.active.card ∧
      E.mass.card + 3*T.card ≤ D.mass.card ∧
      ∃ f, E.Routes k f T ∧ Set.InjOn f ↑T := by
  obtain ⟨R,Q,F,e,hn⟩ := a.activate
  let E := e.apply
  have hp' : (D.retire X z).Bound (2*P+1) := fun g => (hp g).trans (by omega)
  have hact : E.active = D.active \ X := sdiff_empty
  refine ⟨E,e.standard ho,e.aligned ha,fun g => (e.bounded hb ht g).trans (by omega),
    fun g => (e.bound hp' g).trans hK,hact.symm ▸ sdiff_subset,?_,?_,?_⟩
  · rw [hact,← a.paired]
    exact card_sdiff_add_card_eq_card a.active
  · have hmass : E.mass ⊆ D.mass \ Y := by simpa using
      (show E.mass \ ∅ ⊆ D.mass \ Y from e.budget)
    rw [← a.cost]
    exact (Nat.add_le_add_right (card_le_card hmass) _).trans_eq
      (card_sdiff_add_card_eq_card a.charge)
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  choose! f hf using (fun i hi => (a.shelter i hi).2.2)
  refine ⟨f,?_,?_⟩
  · intro i hi
    obtain ⟨hg,⟨b,w,hb⟩,hr,_⟩ := hf _ hi
    have hv : f i ∉ Y \ ∅ := fun h => disjoint_left.mp a.clear (mem_sdiff.mp h).1 hg
    have he : E.Pair (f i) b (.input i) w := by
      have he : E.form (f i) = D.form (f i) := ite_eq_right hv
      unfold Pair
      rw [he]
      exact hb
    refine ⟨⟨_,_,_,?_,?_,he,Or.inl ⟨rfl,?_⟩⟩⟩
    · rw [hact]
      exact mem_sdiff.mpr ⟨(a.shelter _ hi).1,disjoint_right.mp a.apart hi⟩
    · exact (e.expense_eq _).le.trans (a.shelter _ hi).2.1
    apply Subset.antisymm _ (singleton_subset_iff.mpr he.left)
    intro g h
    obtain ⟨hl,hg⟩ := mem_filter.mp h
    change Wire.input i ∈ (if g ∈ Y \ ∅ then F g else D.form g).deps at hg
    split at hg
    · rename_i hu
      exact (hn _ (mem_sdiff.mp hu).1 _ hi hg).elim
    rename_i hu
    exact mem_singleton.mpr ((mem_insert.mp (hr (mem_filter.mpr ⟨hl,hg⟩))).resolve_right
      (by simpa using hu))
  intro i hi j hj he
  obtain ⟨_,⟨b,w,hb⟩,_⟩ := hf _ hi
  exact (hf _ hj).2.2.2 i hi (he ▸ hb.left)

end Cluster

end QGCT.Quantum.Residual.Frame
