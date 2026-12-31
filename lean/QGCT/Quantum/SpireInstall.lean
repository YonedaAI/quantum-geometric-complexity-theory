module

public import QGCT.Quantum.SpirePackets
public import QGCT.Quantum.BranchSingleton

/-!
# Installing the intervention preserves the private relay
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i : Fin n} {x z : BitString n}
    {g h v : Fin C.size} {p w : Wire n C.size} {b : Bool} {Y : Finset (Fin C.size)}
    {T : Finset (Fin n)} {e : ℕ} {V L : Finset (Fin C.size)}

open scoped Classical

variable {f f' : Fin C.size → Form (Wire n C.size)} {μ μ' : Fin n → Fin C.size}
    {T' : Finset (Fin n)} {V' : Finset (Fin C.size)}

namespace Packet

variable (a : D.Packet k P X T Y V z f μ)

include a

lemma activate :
    ∃ R Q, (D.retire X z).Change (2*P+1) ∅ Y ∅ Y z R Q f := by
  choose! R Q hu using (fun g hg => (a.edits g hg).2)
  let L := D.retire X z
  have hv (g) (hg : g ∈ Y \ ∅) :
      L.Edit (2*P+1) ∅ Y ∅ Y z g (R g ∪ Q g) ∅ (f g) := by
    obtain ⟨hr,hc,hq,ht,ho,hl,hp,hf⟩ := hu _ (mem_sdiff.mp hg).1
    obtain ⟨hs,he⟩ := retire_pins (z:=z) a.active hr hq
    exact ⟨hs,(card_union_le _ _).trans (by omega),le_rfl,by simp,ho,hl,hp,
      fun x px h _ => hf x px (he x h).1 (he x h).2⟩
  have hb : L.Batch (2*P+1) ∅ Y ∅ Y z := by
    exact ⟨empty_subset _,a.charge,empty_subset _,le_rfl,by simp,by omega,notMem_empty _,
      by simp,fun g hg => ⟨_,_,_,hv g hg⟩⟩
  exact ⟨_,_,hb,hv⟩

theorem install (ho : D.standard) (ha : D.aligned) (hb : D.bounded P)
    (hp : D.Bound P) (ht : 2 ≤ P) (hK : 12*(2*P+1)+2 ≤ K) :
    ∃ E : Frame C A π, E.standard ∧ E.aligned ∧ E.bounded K ∧ E.Bound K ∧
      E.active ⊆ D.active ∧ E.active.card + 3*T.card = D.active.card ∧
      E.mass.card + 11*T.card ≤ D.mass.card ∧
      E.Routes k μ T := by
  obtain ⟨R,Q,e⟩ := a.activate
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
  have eq (g) (hg : g ∉ Y) : E.form g = D.form g :=
    ite_eq_right (fun h => hg (mem_sdiff.mp h).1)
  have revised (g) (hg : g ∈ Y) : E.form g = f g :=
    ite_eq_left (mem_sdiff.mpr ⟨hg,notMem_empty _⟩)
  have sub (w) : E.readers w ⊆ D.readers w := by
    intro g h
    obtain ⟨hl,hd⟩ := mem_filter.mp h
    by_cases hg : g ∈ Y
    · rw [revised _ hg] at hd
      exact mem_filter.mpr ⟨hl,(a.edits _ hg).1 hd⟩
    rw [eq _ hg] at hd
    exact mem_filter.mpr ⟨hl,hd⟩
  intro i hi
  obtain ⟨ha,hc,b,p,w,hp,hr⟩ := a.path _ hi
  have hn : μ i ∉ Y := disjoint_right.mp a.clear (a.marks _ hi)
  have he : E.Pair (μ i) b w p := by unfold Pair;rw [eq _ hn];exact hp
  refine ⟨⟨_,_,_,?_,(e.expense_eq _).le.trans hc,he,?_⟩⟩
  · rw [hact]
    exact mem_sdiff.mpr ⟨ha,disjoint_right.mp a.apart hi⟩
  rcases hr with ⟨rfl,hr,hf⟩|⟨v,hv,rfl,hr,hf,hu,hx,ho,hs⟩
  · left
    refine ⟨rfl,Subset.antisymm ?_ (singleton_subset_iff.mpr he.left)⟩
    intro g h
    rcases mem_insert.mp (hr (sub _ h)) with rfl|hg
    · exact mem_singleton_self _
    have hh := (mem_filter.mp h).2
    rw [revised _ hg] at hh
    exact (hf _ hg hh).elim
  right
  have hr' : E.form v = .pass (.lit (.input i) true) := (revised _ hv).trans hf
  refine ⟨v,rfl,?_,⟨_,hr'⟩,?_,(e.expense_eq _).le.trans hx,ho⟩
  · apply Subset.antisymm
    · intro g h
      have hg := hr (sub _ h)
      by_contra he
      have hh := (mem_filter.mp h).2
      rw [revised _ hg] at hh
      exact hs _ hg (notMem_singleton.mp he) hh
    apply singleton_subset_iff.mpr
    exact mem_filter.mpr ⟨D.mass_live (a.charge hv),by rw [hr'];exact mem_singleton_self _⟩
  exact Subset.antisymm ((sub _).trans hu.subset) (singleton_subset_iff.mpr he.left)

end Packet

end QGCT.Quantum.Residual.Frame
