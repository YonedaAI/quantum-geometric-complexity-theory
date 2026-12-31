module

public import QGCT.Quantum.CanopyReturn

/-!
# Joining homogeneous trees at a common successor
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}
variable {ρ : ℕ} {J B : Finset (Fin C.size)}

namespace Crown

variable (a : D.Dense k P X Y ρ) (F : D.Crown k P X Y ρ g b T U J)

include F a

lemma separated (G : D.Crown k P X Y ρ h b S V L) (hd : Disjoint U V) :
    Disjoint T S := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨r,hr,p,hp⟩ := F.leaves _ hi
  obtain ⟨s,hs,w,hw⟩ := G.leaves _ hj
  have ht : D.Twins i r s := ⟨hp.left,hw.left,fun v => disjoint_left.mp hd hr (v.symm ▸ hs)⟩
  obtain ⟨_,he⟩ := a.other (mem_sdiff.mp (F.labels hi)).1 ht hp
  have := he.bit hw
  cases b <;> contradiction

lemma orientation (G : D.Crown k P X Y ρ h c S V L)
    (hg : q ∈ D.exits g) (hh : q ∈ D.exits h) : b = c := by
  obtain ⟨_,ep⟩ := F.continues a hg
  obtain ⟨_,ew⟩ := G.continues a hh
  simpa using ep.bit ew

lemma together (G : D.Crown k P X Y ρ h b S V L)
    (hg : q ∈ D.exits g) (hh : q ∈ D.exits h) (hn : g ≠ h)
    (hc : T.card+S.card ≤ 6) (hb : T.card+S.card ≤ ρ) :
    D.Crown k P X Y ρ q b (T ∪ S) (insert q (U ∪ V)) (insert q (J ∪ L)) := by
  have h₁ := F.single_user a hg
  have h₂ := G.single_user a hh
  have hgu : q ∉ U := fun u => (exit_lt hg).not_ge (F.linked.le _ u)
  have hhv : q ∉ V := fun u => (exit_lt hh).not_ge (G.linked.le _ u)
  have hd := F.linked.separate G.linked hn h₁ h₂ hhv hgu
  have ht := F.separated a G hd
  have hs := card_union_of_disjoint ht
  have hm := F.pos
  have hm' := G.pos
  have hq := (F.safe.step hg).clear
  obtain ⟨r,hr⟩ := a.two hq.mass hg hh (fun he => hn (Wire.gate.inj he.symm))
  have hr' := a.outside (live_exit hg) h₁
  have hj : J ∪ L ⊆ U ∪ V := union_subset_union F.internal G.internal
  refine ⟨union_subset F.labels G.labels,by omega,by omega,F.linked.combine G.linked h₁ h₂,?_,
    insert_subset_insert _ hj,insert_subset hr' (union_subset F.rest G.rest),?_,
    Or.inr ⟨_,_,_,hr⟩,?_,?_,?_,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with e|e
    · obtain ⟨l,hl,w,hp⟩ := F.leaves _ e
      exact ⟨l,mem_insert_of_mem (mem_union_left _ hl),w,hp⟩
    obtain ⟨l,hl,w,hp⟩ := G.leaves _ e
    exact ⟨l,mem_insert_of_mem (mem_union_right _ hl),w,hp⟩
  · rw [card_insert_of_notMem (fun e => notMem_union.mpr ⟨hgu,hhv⟩ (hj e)),
      card_union_of_disjoint (hd.mono F.internal G.internal)]
    have := F.size
    have := G.size
    omega
  · by_cases he : T.card ≤ 3
    · exact (F.short he).step hg
    exact (G.short (by omega)).step hh
  · intro he
    by_cases h : T.card = 1
    · exact (F.leaf h).step hg
    exact (G.leaf (by omega)).step hh
  · omega
  · have hf := hr.constant a.toRules (F.full.spread (S:=T ∪ S) subset_union_left)
      (G.full.spread subset_union_right)
    exact Holds.weaken hf (by omega)
  intro i Q hQ
  have hT := subset_union_left.trans hQ
  have hS := subset_union_right.trans hQ
  refine insert_subset ?_ (union_subset (F.partialPay i Q hT) (G.partialPay i Q hS))
  by_cases he : i ∈ T
  · have hu : S ⊆ Q := fun j hj => (mem_insert.mp (hS hj)).resolve_left
      (fun v => disjoint_left.mp ht he (v ▸ hj))
    exact a.forced hq hh (G.full.spread hu) (G.short_cost.trans (by decide))
  have hu : T ⊆ Q := fun j hj => (mem_insert.mp (hT hj)).resolve_left (fun v => he (v ▸ hj))
  exact a.forced hq hg (F.full.spread hu) (F.short_cost.trans (by decide))

end Crown

lemma Dense.leaf (a : D.Dense k P X Y ρ) (hg : g ∈ D.frontline k X Y) :
    ∃ i b, D.Crown k P X Y ρ g b {i} {g} ∅ := by
  obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hg
  obtain ⟨q,ht⟩ := twins_of_double hi hr
  obtain ⟨b,w,hp⟩ := a.pair (mem_sdiff.mp hi).1 ht
  have hs := safe_reader (mem_sdiff.mp hi).1 hr
  refine ⟨i,b,singleton_subset_iff.mpr hi,by simp,by simpa using a.positive,Linked.single _ _,?_,empty_subset _,
    empty_subset _,by simp,Or.inl hg,hs.shorter.shorter,fun _ => hs.shorter,fun _ => hs,?_,
    fun _ _ _ => empty_subset _⟩
  · exact fun _ he => ⟨g,mem_singleton_self _,w,(mem_singleton.mp he).symm ▸ hp⟩
  rw [card_singleton]
  exact hp.force a.toRules (D.raw P b (mem_singleton_self _))

end Frame
end QGCT.Quantum.Residual
