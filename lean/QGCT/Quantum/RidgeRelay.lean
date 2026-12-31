module

public import QGCT.Quantum.RidgeAccess

/-!
# At most seven gates can be internal positive relays
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {x : BitString n} {g h q u v : Fin C.size}
    {p w : Wire n C.size} {b : Bool} {Y H : Finset (Fin C.size)} {T : Finset (Fin n)} {d e : ℕ}
    {U V : Finset (Fin C.size)} {r : Fin C.size} {β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Pent.Comparator

open Quad.Comparator (coreSet Door)

variable (a : Comparator D k P X Y T b U V F β g h q u)

include a

omit a in
def relays (D : Frame C A π) (T : Finset (Fin n)) (U : Finset (Fin C.size)) (q : Fin C.size) :=
  insert q (D.marks T \ U)

lemma relay_cap : (relays D T U q).card ≤ 7 := by
  exact (card_insert_le _ _).trans (by
    rw [card_sdiff_of_subset a.marks,a.dual_count,← a.total]
    have := a.label_cap
    omega)

lemma relay {m : Fin C.size} (e : Immediate D P Y T b β V g h q u H)
    (hd : Door D T g h q u m (.gate v)) (hv : v ∈ H) :
    Side D P T b β v ∨ v ∈ relays D T U q ∧ ∃ p, Door D T g h q u v p ∧
      D.Holds (8*P) T b 4 (fun x => sig C v x = traceAt C x p) := by
  by_cases hl : v ∈ coreSet D T V {g,h} q
  swap
  · exact Or.inl (e.side _ hv hl)
  rcases mem_insert.mp hl with rfl|hl
  · obtain ⟨p,hp⟩ := a.successor a.hβ a.readers a.color.choose_spec a.before
    refine Or.inr ⟨mem_insert_self _ _,p,⟨_,_,hp,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,?_⟩
    apply (Holds.join a.forced (hp.value a.grade T b)).map
    intro x hx
    rw [hx.2,hx.1]
    simpa using merge_passes (!b) (traceAt C x p)
  rcases mem_union.mp hl with hl|hl
  swap
  · exact Or.inl (Or.inl (Holds.weaken (a.assigned _ hl) (by decide)))
  rcases mem_union.mp hl with hl|hl
  swap
  · rcases mem_insert.mp hl with rfl|hl
    · exact Or.inl (Or.inl (Holds.weaken a.forced (by decide)))
    exact (a.not_beta (mem_singleton.mp hl ▸ hd)).elim
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hl
  obtain ⟨r,hr,w,hp⟩ := a.represented_bit _ hi
  by_cases hu : v ∈ U
  · have hv := a.unique_leaf _ (a.targets hi) _ hu _ hr he hp.left
    subst v
    exact Or.inl (Or.inl (Holds.weaken (hp.force a.grade (D.raw _ _ hi)) (by decide)))
  have hn := ne_of_mem_of_not_mem hr hu
  obtain ⟨p,hw⟩ := a.other (mem_sdiff.mp (a.targets hi)).1 ⟨hp.left,he,hn⟩ hp
  refine Or.inr ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,hi,he⟩,hu⟩),
    p,⟨_,_,hw,Or.inr (Or.inr ⟨i,hi,rfl⟩)⟩,?_⟩
  apply Holds.weaken (d:=1) _ (by decide)
  apply (Holds.join (D.raw (8*P) b hi) (hw.value a.grade T b)).map
  intro x e
  rw [e.2,e.1]
  simpa using merge_passes (!b) (traceAt C x p)

lemma obstructed (hr : D.Pair u b (.gate h) p) (hs : Side D P T b β v)
    (he : D.Holds (8*P) T b d (fun x => traceAt C x p = sig C v x))
    (hd : d ≤ 28) : False := by
  rcases hs with hf|⟨i,hi,hn,hf⟩
  · exact a.still hr ((he.join hf).map fun _ h => h.1.trans h.2) (by omega)
  exact a.no_copy hr hi hn ((he.join hf).map fun _ h => h.1.trans h.2) (by omega)

end Pent.Comparator

end QGCT.Quantum.Residual.Frame
