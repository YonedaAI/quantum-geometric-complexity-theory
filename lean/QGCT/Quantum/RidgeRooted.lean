module

public import QGCT.Quantum.RidgeReject

/-!
# Every one-root component has a terminal comparator
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {b : Bool} {Y : Finset (Fin C.size)}
    {T : Finset (Fin n)} {U V : Finset (Fin C.size)} {r t : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Rooted

variable (a : D.Rooted k P X Y T b U V F q)

include a

lemma same : Basin.homogeneous D V b := by
  intro r hr
  by_cases h : r = q
  · subst r
    exact a.begins.color
  obtain ⟨u,_,hu⟩ := a.arms _ hr h
  obtain ⟨t,_,ht⟩ := hu.pair
  exact ⟨_,_,ht⟩

lemma below (ht : t ∈ V) : D.BelowRoot k P X Y U V b q t := by
  obtain ⟨u,hu⟩ := a.ancestor a.same ht
  by_cases ne : u = q
  · exact ne ▸ hu
  obtain ⟨r,hr,he⟩ := a.arms _ hu.1 ne
  exact (hu.2.1.clean a.toBasin hr he.after).elim

lemma returns_bound : (F ∩ D.marks T).card ≤ 3 := by
  have hm : (U \ D.contacts U q).card ≤ 3 := by
    rw [card_sdiff_of_subset (show D.contacts U q ⊆ U from filter_subset _ _),a.five]
    have := a.begins.contacts
    omega
  refine le_trans (a.limited le_rfl ?_) hm
  intro g hg i hi r hr h
  obtain ⟨v,hv,he⟩ := a.from_inside (mem_inter.mp hr).1
  exact mem_sdiff.mpr ⟨hg,fun hc => a.prevent (a.below hv) hi h
    (a.contact_exit a.base hc) hr he⟩

theorem terminal_pair (he : D.ExcludesPent k P X Y) : D.TerminalPair k X Y U V :=
  a.toPent.terminal he a.same a.returns_bound

end Rooted

end QGCT.Quantum.Residual.Frame
