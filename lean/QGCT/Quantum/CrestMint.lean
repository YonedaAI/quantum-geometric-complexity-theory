module

public import QGCT.Quantum.CrestEdits

/-!
# One marker and an optional second protection
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {p : Wire n C.size} {b : Bool}
    {Y H : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)}
    {r : Fin C.size} {β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace RelayPair

variable (a : D.RelayPair k P X Y T b β g h u)

include a

lemma mint (hh : D.heavy k ⊆ Y) (hp : H ⊆ D.paid (8*P) Y T b)
    (hg : g ∈ H) (h' : h ∈ H) (h₁ : u ∉ H) (h₂ : v ∉ H)
    (hc : H.card + ({u,v} : Finset _).card = 4*T.card)
    (hr : D.Pair u b (.gate h) p)
    (he : u = v ∨ D.Promise (8*P) T (fun _ => b) b p v) :
    ∃ G, D.Dispatch k (8*P) T {β} H {u,v} (fun _ => b) G (fun _ => u) (fun _ => v) ∧
      Disjoint X (T ∪ {β}) ∧ Disjoint Y (insert u H) := by
  obtain ⟨G,hu,hv,hed⟩ := a.edits hp hg h'
  have hcase (r) (hg : r ∈ H) (hne : r ≠ h) : Wire.input β ∉ (G r).deps := by
    intro e
    have hh : r ∈ D.readers (.input β) := mem_filter.mpr
      ⟨D.mass_live (mem_filter.mp (hp hg)).1,(hed _ hg).1 e⟩
    rw [a.twins a.hβ a.readers] at hh
    have eq := (mem_insert.mp hh).resolve_right (notMem_singleton.mpr hne)
    subst r
    rw [hu] at e
    exact notMem_empty _ e
  have hs := safe_reader a.hβ a.readers.second
  have ht := (hs.step a.after).clear
  refine ⟨G,⟨fun _ h => active_selected (mem_sdiff.mp (a.targets h)).1,
    disjoint_singleton_right.mpr a.fresh,disjoint_insert_right.mpr
    ⟨h₁,disjoint_singleton_right.mpr h₂⟩,hp.trans (filter_subset _ _),
    by rw [card_singleton,mul_one,mul_one];exact a.size,hc,
    by simp [cover],hed,?_⟩,disjoint_union_right.mpr ⟨disjoint_right.mpr
      (fun _ h => unassigned (mem_sdiff.mp (a.targets h)).1),
      disjoint_singleton_right.mpr (unassigned a.hβ)⟩,disjoint_insert_right.mpr
    ⟨ht.free,disjoint_right.mpr (fun _ h => (mem_filter.mp (hp h)).2.1)⟩⟩
  intro i hi
  rw [mem_singleton.mp hi]
  refine ⟨active_selected a.hβ,affordable a.hβ,?_,h,h',hv,
    a.only_exit a.hβ a.readers.swap a.after,?_,hs.clear.out,hcase,b,p,hr,
    (a.pair_ne ht hr).symm,he⟩
  · rw [a.twins a.hβ a.readers]
    exact insert_subset hg (singleton_subset_iff.mpr h')
  by_contra! hv'
  exact hs.clear.free (hh (mem_filter.mpr ⟨hs.live,lt_of_lt_of_le hv' (Nat.le_add_right _ _)⟩))

end RelayPair

namespace Quad.Comparator

variable (a : Comparator D k P X Y T b U V F β g h q u)

include a

lemma mint (hh : D.heavy k ⊆ Y) (hp : H ⊆ D.paid (8*P) Y T b)
    (hm : coreSet D T V F q ⊆ H) (h₁ : u ∉ H) (h₂ : v ∉ H)
    (hc : H.card + ({u,v} : Finset _).card = 16)
    (hr : D.Pair u b (.gate h) p)
    (he : u = v ∨ D.Promise (8*P) T (fun _ => b) b p v) :
    ∃ G, D.Dispatch k (8*P) T {β} H {u,v} (fun _ => b) G (fun _ => u) (fun _ => v) ∧
      Disjoint X (T ∪ {β}) ∧ Disjoint Y (insert u H) := by
  have hf : F ⊆ H := fun _ h => hm (mem_insert_of_mem
    (mem_union_left _ (mem_union_right _ h)))
  exact a.relay_pair.mint hh hp (hf a.first) (hf a.second) h₁ h₂
    (by rw [a.four];exact hc) hr he

end Quad.Comparator

end QGCT.Quantum.Residual.Frame
