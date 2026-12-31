module

public import QGCT.Quantum.BranchStage

/-!
# Paying for a merge and its two private predecessors backwards
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {x : BitString n} {g h q u : Fin C.size} {p : Wire n C.size} {b : Bool}
    {Y H : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {f : Form (Wire n C.size)}
    {L : Finset (Fin C.size)} {t : Fin C.size} {W : Finset (Fin C.size)}

open scoped Classical

lemma exhausted.prune (a : D.exhausted P X Y) (hx : T ⊆ D.active)
    (hd : Disjoint X T) (ht : T.card ≤ 3)
    (hh : H ⊆ D.paid P Y T b) (hq : D.Clear Y q) (hn : q ∉ H)
    (hw : ∀ g ∈ W, D.Clear Y g ∧ D.exits g = {q})
    (ha : Disjoint (insert q H) W) (hu : D.exits q ⊆ H)
    (hf : ∀ g ∈ D.exits q, D.FixedAt P T b 1 (.gate g) b)
    (hc : 4*T.card ≤ H.card + 1 + W.card) : False := by
  let L := insert q H
  have hs : L ⊆ D.mass := insert_subset hq.mass (hh.trans (filter_subset _ _))
  have he : D.Plan P T L {q} L W (fun _ => b) := by
    refine ⟨hx,hs,fun _ h => (hw _ h).1.mass,ha,
      singleton_subset_iff.mpr (mem_insert_self _ _),le_rfl,?_,by omega,?_,?_,?_,?_⟩
    · rwa [show L.card = H.card + 1 from card_insert_of_notMem hn]
    · exact notMem_union.mpr ⟨fun h => hq.out (mem_singleton.mp h).symm,
        fun h => (hw _ h).1.out rfl⟩
    · intro g hg t h
      obtain rfl := mem_singleton.mp hg
      exact mem_sdiff.mpr ⟨mem_insert_of_mem (hu h),fun he => hn (mem_singleton.mp he ▸ hu h)⟩
    · refine ⟨fun _ => 0,fun g hg => ⟨by exact (show 0 < 9 by decide),?_⟩⟩
      intro u hu
      exact Or.inl (mem_insert.mpr (Or.inl (mem_singleton.mp ((hw _ hg).2 ▸ hu))))
    intro g hg
    obtain ⟨he,hn⟩ := mem_sdiff.mp hg
    have hK : g ∈ H := (mem_insert.mp he).resolve_left (notMem_singleton.mp hn)
    by_cases h : g ∈ D.exits q
    · obtain ⟨R,hR,hr,hv⟩ := hf _ h
      exact ⟨R,T,.pass (.fixed b),hR,by omega,le_rfl,ht.trans (by decide),.pass _,fun _ => .fixed _,
        by simp [Form.deps,Atom.deps],fun x px h u => (hv _ px h u).symm⟩
    obtain ⟨f,hl,hf,R,hR,hr,hv⟩ := (mem_filter.mp (hh hK)).2.2
    refine ⟨R,T,f,hR,hr,le_rfl,ht.trans (by decide),hl.ordinary,fun _ => hl,?_,hv⟩
    intro p hp
    have pr := D.prior _ _ (hf hp)
    have hu : g ∈ D.exits p := mem_filter.mpr ⟨D.mass_live (hs he),hf hp⟩
    refine ⟨pr.1,pr.2,notMem_union.mpr ⟨?_,?_⟩,g,he,hf hp⟩
    · exact fun e => h (mem_singleton.mp e ▸ hu)
    exact fun e => hn ((hw _ e).2 ▸ hu)
  have hy : Disjoint Y (L ∪ W) := by
    apply disjoint_right.mpr
    intro g h
    rcases mem_union.mp h with h|h
    · rcases mem_insert.mp h with rfl|h
      · exact hq.free
      exact (mem_filter.mp (hh h)).2.1
    exact (hw _ h).1.free
  have eq := a _ _ _ _ _ _ he hd hy
  exact (notMem_empty q) (eq ▸ mem_union_left _ (show q ∈ L from mem_insert_self _ _))

end QGCT.Quantum.Residual.Frame
