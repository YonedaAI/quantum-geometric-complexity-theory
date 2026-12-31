module

public import QGCT.Quantum.PairedSide

/-!
# Remembering companion values through each change of address
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Scope
open QGCT.Quantum.Bridge Equiv.Perm

variable {m k : ℕ} {J : Type} {D X : Finset (Fin m)} {p a b u w v q d : Fin m}
    {R : Finset (Arc m)} {L S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}
    {key : Fin (m*m) → Fin (m*m)} {z : BitString (m*m)}
    {A : Device D X p R S read}

open scoped Classical

structure Route (B : Device D X p (insert (a,b) R) S read) (u w v : Fin m)
    (key : Fin (m*m) → Fin (m*m)) (z : BitString (m*m)) : Prop
    extends Bridge.Ports D p a b u w v where
  vacant : ¬ (a ∈ X ∧ b ∈ X)
  pending : ∀ x y, (x,y) ∈ R → x ∈ D ∧ y ∈ D
  old : recorded B key z

namespace Route

variable {B : Device D X p (insert (a,b) R) S read} (h : Route B u w v key z)

def move : Device (zone D u w v) X p R (insert (edge u w) S) read :=
  (widen B _).relocate h.toPorts (mem_insert_self _ _) h.vacant

include h

lemma original {x y : Fin m} (hx : x ∈ D) (hy : y ∈ D) (hn : x ≠ p)
    (he : (x,y) ≠ (a,b)) :
    ∀ s t, h.move.graph s t x y ↔ B.graph s t x y := by
  intro s t
  have := h.first
  have := h.middle
  have := h.last
  simp only [move,Device.relocate,widen,relay]
  grind

lemma stationary : ∀ s t x y j, j ∈ zone D u w v →
    (h.move.graph s x w j ↔ h.move.graph t y w j) := by
  intro s t x y j _
  have := h.middle
  have := h.source
  have := h.backup
  have := h.fstMid
  simp only [move,Device.relocate,widen,relay]
  grind

omit h in
lemma subset : D ⊆ zone D u w v :=
  (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))

lemma spare_in (x : Fin m) (hx : x ∉ D) : x ≠ p :=
  (ne_of_mem_of_not_mem h.backup hx).symm

lemma spare (x : Fin m) (hx : x ∉ D) (y : Fin m) :
    (x,y) ∉ R ∧ (y,x) ∉ R :=
  ⟨fun he => hx (h.pending _ _ he).1,fun he => hx (h.pending _ _ he).2⟩

omit h in
lemma zone_size : (zone D u w v).card ≤ D.card + 3 := by
  have := card_insert_le v (insert w (insert u D))
  have := card_insert_le w (insert u D)
  have := card_insert_le u D
  unfold zone
  omega

lemma returned (hq : q ∉ zone D u w v) (he : key (edge u w) = edge w u) :
    ∃ E : Finset (Fin m), D ⊆ E ∧ E.card ≤ D.card+5 ∧
      ∃ C : Device E X p R (insert (edge u w) S) read, recorded C key z := by
  have hw : w ∈ zone D u w v := by simp [zone]
  have hu : u ∈ zone D u w v := by simp [zone]
  have hn : w ∉ X := fun hw => h.middle (B.sub hw)
  have hp := h.spare_in _ h.middle
  let E := insert q (zone D u w v)
  let C := reverse h.move hw hn hp hq u (z (edge w u)) h.stationary
  have hs : D ⊆ E := (subset (u:=u) (w:=w) (v:=v) (D:=D)).trans (subset_insert _ _)
  refine ⟨E,hs,?_,C,update_record h.old C hs ?_ ?_⟩
  · have := card_insert_le q (zone D u w v)
    have := zone_size (u:=u) (w:=w) (v:=v) (D:=D)
    unfold E
    omega
  · intro x hx y hy ne e s t
    exact Iff.trans (by simp [C,reverse,split,ne_of_mem_of_not_mem hx h.middle,
      ne_of_mem_of_not_mem ((subset (u:=u) (w:=w) (v:=v) (D:=D)) hx) hq,(subset (u:=u) (w:=w) (v:=v) (D:=D)) hy])
      (h.original hx hy ne e s t)
  exact ⟨w,mem_insert_of_mem hw,u,mem_insert_of_mem hu,hp,(h.spare _ h.middle _).1,he,
    reverse_bit hw hn hp hq hu _ h.stationary⟩

lemma adjoining {r : Fin m} (hr : r ∈ zone D u w v) (hn : r ∉ D)
    (hq : q ∉ zone D u w v) (hd : d ∉ insert q (zone D u w v))
    (he : key (edge u w) = edge r q ∨ key (edge u w) = edge q r) :
    ∃ E : Finset (Fin m), D ⊆ E ∧ E.card ≤ D.card+5 ∧
      ∃ C : Device E X p R (insert (edge u w) S) read, recorded C key z := by
  let E := insert d (insert q (zone D u w v))
  let C := side h.move hq hd z
  have hu : D ⊆ zone D u w v := subset
  have hs : D ⊆ E := hu.trans ((subset_insert _ _).trans (subset_insert _ _))
  refine ⟨E,hs,?_,C,update_record h.old C hs ?_ ?_⟩
  · have := card_insert_le q (zone D u w v)
    have := card_insert_le d (insert q (zone D u w v))
    have := zone_size (u:=u) (w:=w) (v:=v) (D:=D)
    unfold E
    omega
  · intro x hx y hy ne e s t
    exact (side_keep h.move hq hd z (hu hx) ne (hu hy) s t).trans
      (h.original hx hy ne e s t)
  have hp := h.spare_in _ hn
  have hr' : r ∈ E := mem_insert_of_mem (mem_insert_of_mem hr)
  have hq' : q ∈ E := mem_insert_of_mem (mem_insert_self _ _)
  have hv := side_bit h.move hq hd z hr hp
  rcases he with he|he
  · exact ⟨r,hr',q,hq',hp,(h.spare _ hn _).1,he,fun s x => (hv s x).1⟩
  exact ⟨q,hq',r,hr',h.spare_in _ (fun h => hq (hu h)),(h.spare _ hn _).2,he,
    fun s x => (hv s x).2⟩

end Route

end QGCT.Quantum.Paired
