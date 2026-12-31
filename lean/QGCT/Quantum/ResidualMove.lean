module

public import QGCT.Quantum.ResidualPadding

/-!
# Relocating a bit with any bounded set of guard endpoints

W is the set of vertices awaiting side insertion. Avoid it when
choosing the relay and successor. A guard endpoint is either in W
or one of the two endpoints of its own address. In the latter case
the reverse edge is already prescribed.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open Equiv.Perm

variable {m k t : ℕ} {J : Type} {D X W B : Finset (Fin m)} {p a b u w v q d : Fin m}
    {R : Finset (Arc m)} {L S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}
    {U : Fin (m*m) → Finset (Fin m)} {z : BitString (m*m)}
    {A : Device D X p R S read}

open scoped Classical

open QGCT.Quantum.Paired Equiv

def pair (i : Fin (m*m)) := (finProdFinEquiv.symm i : Arc m)

@[simp] lemma pair_edge (u w : Fin m) : pair (edge u w) = (u,w) :=
  finProdFinEquiv.symm_apply_apply _

def back (i : Fin (m*m)) := edge (pair i).2 (pair i).1

@[simp] lemma back_edge (u w : Fin m) : back (edge u w) = edge w u := by simp [back]

structure Pending (A : Device D X p R S read) (B W : Finset (Fin m))
    (L : Finset (Fin (m*m))) (U : Fin (m*m) → Finset (Fin m)) (z : BitString (m*m)) : Prop where
  apart : Disjoint D W
  common : B ⊆ W
  chosen : S ⊆ L
  reverse : recorded A back z
  safe : ∀ i ∈ S, ∀ r ∈ U i,
    r ∈ D ∪ W ∧ r ∉ X ∧ r ≠ p ∧ (r ∈ W ∨ r = (pair i).1 ∨ r = (pair i).2)

variable {G : Device D X p (insert (a,b) R) S read}

lemma shift (h : Route G u w v back z) (hq : q ∉ zone D u w v) :
    ∃ C : Device (insert q (zone D u w v)) X p R (insert (edge u w) S) read,
      recorded C back z := by
  have hw : w ∈ zone D u w v := by simp [zone]
  have hu : u ∈ zone D u w v := by simp [zone]
  have hn : w ∉ X := fun hw => h.middle (G.sub hw)
  have hp := h.spare_in _ h.middle
  let C := Paired.reverse h.move hw hn hp hq u (z (edge w u)) h.stationary
  have hs : D ⊆ zone D u w v := Route.subset
  refine ⟨C,update_record h.old C (hs.trans (subset_insert _ _)) ?_ ?_⟩
  · intro x hx y hy ne e s t
    exact Iff.trans (by simp [C,Paired.reverse,Paired.split,ne_of_mem_of_not_mem hx h.middle,
      ne_of_mem_of_not_mem (hs hx) hq,hs hy]) (h.original hx hy ne e s t)
  exact ⟨w,mem_insert_of_mem hw,u,mem_insert_of_mem hu,hp,(h.spare _ h.middle _).1,back_edge _ _,
    reverse_bit hw hn hp hq hu _ h.stationary⟩

theorem move (h : Pending G B W L U z) (ha : a ∈ D) (hb : b ∈ D) (hn : a ≠ p)
    (hx : ¬ (a ∈ X ∧ b ∈ X))
    (hr : ∀ x y, (x,y) ∈ R → x ∈ D ∧ y ∈ D)
    (hu : u ∉ D ∪ W) (hw : w ∉ D ∪ W) (ne : u ≠ w) (he : edge u w ∈ L)
    (hf : ∀ r ∈ U (edge u w), r ∈ D ∪ W → r ∈ B)
    (hs : (U (edge u w)).card ≤ t) (hm : D.card + 2*W.card + (4+2*t) ≤ m) :
    ∃ E W', D ⊆ E ∧ E.card + 2*W'.card ≤ D.card + 2*W.card + (4+2*t) ∧
      ∃ C : Device E X p R (insert (edge u w) S) read, Pending C B W' L U z := by
  obtain ⟨hu,huw⟩ := notMem_union.mp hu
  obtain ⟨hw,hww⟩ := notMem_union.mp hw
  let W' := W ∪ (U (edge u w) \ {u,w})
  have hW : W'.card ≤ W.card+t :=
    (card_union_le _ _).trans (Nat.add_le_add_left ((card_le_card sdiff_subset).trans hs) _)
  have hnew (r) (h' : r ∈ U (edge u w)) : r ∉ D :=
    fun e => disjoint_left.mp h.apart e (h.common (hf r h' (mem_union_left _ e)))
  have hdis : Disjoint D W' :=
    disjoint_union_right.mpr ⟨h.apart,disjoint_left.mpr fun r e f => hnew r (mem_sdiff.mp f).1 e⟩
  have hu' : u ∉ W' := by simp [W',huw]
  have hw' : w ∉ W' := by simp [W',hww]
  obtain ⟨v,hv⟩ := spare (D:=insert w (insert u (D ∪ W'))) (by
    have := card_insert_le w (insert u (D ∪ W'))
    have := card_insert_le u (D ∪ W')
    have := card_union_le D W'
    omega)
  simp only [mem_insert,mem_union,not_or] at hv
  have route : Route G u w v back z :=
    ⟨⟨⟨hu,hw,hv.2.2.1,ne,Ne.symm hv.2.1,Ne.symm hv.1⟩,
      G.backup,ha,hb,hn⟩,hx,hr,h.reverse⟩
  have hz : (zone D u w v).card ≤ D.card+3 := Route.zone_size
  obtain ⟨q,hq⟩ := spare (D:=zone D u w v ∪ W') (by
    have := card_union_le (zone D u w v) W'
    omega)
  obtain ⟨hq,hq'⟩ := notMem_union.mp hq
  obtain ⟨C,hC⟩ := shift route hq
  let E := insert q (zone D u w v)
  have hd : D ⊆ E := (Route.subset (u:=u) (w:=w) (v:=v)).trans (subset_insert _ _)
  have hwW : W ⊆ W' := subset_union_left
  refine ⟨E,W',hd,?_,C,?_,h.common.trans hwW,insert_subset he h.chosen,hC,?_⟩
  · have := card_insert_le q (zone D u w v)
    unfold E
    omega
  · simp [E,zone,hq',hv.2.2.2,hu',hw',hdis]
  intro i hi r h'
  rcases mem_insert.mp hi with rfl|hi
  · have hr' := hnew _ h'
    refine ⟨?_,fun h => hr' (G.sub h),(ne_of_mem_of_not_mem G.backup hr').symm,?_⟩
    · by_cases ht : r = u ∨ r = w
      · exact mem_union_left _ (by simp [E,zone]; tauto)
      exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨h',by simpa using ht⟩))
    simp only [pair_edge]
    by_cases ht : r = u ∨ r = w
    · exact Or.inr ht
    exact Or.inl (mem_union_right _ (mem_sdiff.mpr ⟨h',by simpa using ht⟩))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.safe _ hi _ h'
  exact ⟨union_subset_union hd hwW h₁,h₂,h₃,h₄.imp_left (fun h => hwW h)⟩

end QGCT.Quantum.Residual
