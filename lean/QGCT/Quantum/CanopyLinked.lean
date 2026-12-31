module

public import QGCT.Quantum.CanopyDense

/-!
# A disjointness criterion for sets of unbranched paths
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
variable {J B : Finset (Fin C.size)}

/-- Every non-root gate has a unique user further up inside the set. -/
structure Linked (D : Frame C A π) (g : Fin C.size)
    (U : Finset (Fin C.size)) : Prop where
  top : g ∈ U
  le : ∀ u ∈ U, u ≤ g
  next : ∀ u ∈ U, u ≠ g → ∃ q ∈ U, D.exits u = {q}

namespace Linked

variable (a : D.Linked g U) (j' : D.Linked h V)

lemma single (D : Frame C A π) (g : Fin C.size) : D.Linked g {g} :=
  ⟨mem_singleton_self _,fun _ h => (mem_singleton.mp h).le,
    fun _ h n => (n (mem_singleton.mp h)).elim⟩

include a

lemma ascend (hu : u ∈ U) (he : D.exits g = {q}) : u < q := by
  have hq : q ∈ D.exits g := he.symm ▸ mem_singleton_self _
  exact lt_of_le_of_lt (a.le u hu) (exit_lt hq)

lemma route (hu : u ∈ U) (he : D.exits g = {q}) : ∃ t ∈ insert q U, D.exits u = {t} := by
  by_cases hn : u = g
  · exact ⟨q,mem_insert_self _ _,hn.symm ▸ he⟩
  obtain ⟨t,ht,hr⟩ := a.next u hu hn
  exact ⟨t,mem_insert_of_mem ht,hr⟩

include j'

lemma combine (ha : D.exits g = {q}) (hb : D.exits h = {q}) :
    D.Linked q (insert q (U ∪ V)) := by
  refine ⟨mem_insert_self _ _,?_,?_⟩
  · intro r hr
    rcases mem_insert.mp hr with rfl|e
    · exact le_rfl
    rcases mem_union.mp e with h|h
    · exact (a.ascend h ha).le
    exact (j'.ascend h hb).le
  intro r hr hn
  rcases mem_union.mp ((mem_insert.mp hr).resolve_left hn) with e|e
  · obtain ⟨t,ht,hr⟩ := a.route e ha
    exact ⟨t,insert_subset_insert _ subset_union_left ht,hr⟩
  obtain ⟨t,ht,hr⟩ := j'.route e hb
  exact ⟨t,insert_subset_insert _ subset_union_right ht,hr⟩

theorem separate (ne : g ≠ h) (ha : D.exits g = {q}) (hb : D.exits h = {r})
    (hq : q ∉ V) (hr : r ∉ U) : Disjoint U V := by
  by_contra he
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp he
  obtain ⟨t,ht,hl⟩ := exists_max_image (U ∩ V) id ⟨p,mem_inter.mpr ⟨hp,hp'⟩⟩
  obtain ⟨h₁,h₂⟩ := mem_inter.mp ht
  obtain ⟨x,hx,hu⟩ := a.route h₁ ha
  obtain ⟨y,hy,hv⟩ := j'.route h₂ hb
  obtain rfl := singleton_injective (hu.symm.trans hv)
  have htx := exit_lt (show x ∈ D.exits t by rw [hu];simp)
  by_cases hg : t = g
  · have eq : x = q := singleton_injective (hu.symm.trans (hg.symm ▸ ha))
    obtain ⟨v,hv,he⟩ := j'.next t h₂ (hg ▸ ne)
    have he' : x = v := singleton_injective (hu.symm.trans he)
    exact hq (eq ▸ he'.symm ▸ hv)
  by_cases hh : t = h
  · have eq : x = r := singleton_injective (hu.symm.trans (hh.symm ▸ hb))
    obtain ⟨v,hv,he⟩ := a.next t h₁ hg
    have he' : x = v := singleton_injective (hu.symm.trans he)
    exact hr (eq ▸ he'.symm ▸ hv)
  obtain ⟨v,hv,he⟩ := a.next t h₁ hg
  obtain ⟨w,hw,hf⟩ := j'.next t h₂ hh
  have he' : x = v := singleton_injective (hu.symm.trans he)
  have hf' : x = w := singleton_injective (hu.symm.trans hf)
  exact (not_le.mpr htx) (hl x (mem_inter.mpr ⟨he'.symm ▸ hv,hf'.symm ▸ hw⟩))

end Linked

end Frame
end QGCT.Quantum.Residual
