module

public import QGCT.Quantum.CrestColor

/-!
# Recovering the distinct labels and colors of the trapped leaves
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {f : Form (Wire n C.size)} {U V : Finset (Fin C.size)}
    {r t : Fin C.size}

open scoped Classical

def origins (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y U : Finset (Fin C.size)) :=
  (D.doubles k X Y).filter fun i => ∃ g ∈ U, g ∈ D.readers (.input i)

lemma origin (hi : i ∈ D.doubles k X Y) (hg : g ∈ U)
    (hr : g ∈ D.readers (.input i)) : i ∈ D.origins k X Y U :=
  mem_filter.mpr ⟨hi,g,hg,hr⟩

namespace Basin

variable (a : D.Basin k P X Y U V)

include a

omit a in
lemma origins_sub : D.origins k X Y U ⊆ D.doubles k X Y := filter_subset _ _

lemma marked : U ⊆ D.marks (D.origins k X Y U) := by
  intro g hg
  obtain ⟨i,hi,r,hr⟩ := front (a.direct hg)
  exact mem_biUnion.mpr ⟨i,origin (double_of_twins hi hr) hg hr.first,hr.first⟩

lemma origin_card (hn : U.Nonempty) : (D.origins k X Y U).card = U.card := by
  obtain ⟨g,hg⟩ := hn
  obtain ⟨i,_⟩ := front (a.direct hg)
  let _ : Nonempty (Fin n) := ⟨i⟩
  choose! f hf hr using fun g hg => mem_biUnion.mp (a.marked (show g ∈ U from hg))
  have hinj : Set.InjOn f (↑U : Set (Fin C.size)) := by
    intro g hg h hh eq
    exact a.unique_leaf (f g) (origins_sub (hf g hg)) _ hg _ hh (hr g hg) (eq ▸ hr h hh)
  have he : U.image f = D.origins k X Y U := by
    apply Subset.antisymm (image_subset_iff.mpr hf)
    intro j hj
    obtain ⟨hj,t,ht,he⟩ := mem_filter.mp hj
    exact mem_image.mpr ⟨_,ht,independent.single a.toRegular.independent (origins_sub (hf _ ht))
      hj (hr _ ht) he⟩
  rw [← he,card_image_of_injOn hinj]

def homogeneous (D : Frame C A π) (V : Finset (Fin C.size)) (b : Bool) :=
  ∀ g ∈ V, ∃ p w, D.Pair g (!b) p w

lemma leaf_color (he : homogeneous D V b) (hg : g ∈ U) (hi : i ∈ D.doubles k X Y)
    (hr : g ∈ D.readers (.input i)) : ∃ w, D.Pair g b (.input i) w := by
  obtain ⟨r,ht⟩ := twins_of_double hi hr
  have hs := (mem_sdiff.mp hi).1
  obtain ⟨c,w,hp⟩ := a.pair hs ht
  obtain ⟨q,hq,hx⟩ := a.next hg
  obtain ⟨_,hu⟩ := a.successor hs ht hp (show q ∈ D.exits g by simp [hx])
  obtain ⟨_,_,hv⟩ := he _ hq
  have eq : c = b := by simpa using hu.bit hv
  exact ⟨w,eq ▸ hp⟩

lemma early (hm : ∀ g ∈ V, g ≤ v) (hg : g ∈ U) : g < v := by
  obtain ⟨q,hq,hx⟩ := a.next hg
  exact (exit_lt (show q ∈ D.exits g by simp [hx])).trans_le (hm _ hq)

end Basin

end QGCT.Quantum.Residual.Frame
