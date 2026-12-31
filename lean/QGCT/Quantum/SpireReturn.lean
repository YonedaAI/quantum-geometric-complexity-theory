module

public import QGCT.Quantum.SpireOffer

/-!
# A returning reader whose other path is blocked by one gate
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {d e : ℕ} {r s t l : Fin C.size} {α : Fin n}

open scoped Classical

/-- A gate forced by a predecessor of the same polarity. The reflexive
case allows a chain with fewer than three links. -/
def Conducts (D : Frame C A π) (b : Bool) (q u : Fin C.size) :=
  u = q ∨ ∃ p, D.Pair u b (.gate q) p

lemma Conducts.before (a : D.Conducts b q u) : q ≤ u := by
  rcases a with e|⟨_,h⟩
  · exact e.ge
  exact (exit_lt h.left).le

/-- A signal can suppress both paths from one active raw label.
Changing the label reaches no other gate earlier than q. -/
structure Return (D : Frame C A π) (k : ℕ) (i : Fin n) (q : Fin C.size) where
  first : Fin C.size
  second : Fin C.size
  block : Fin C.size
  partner : Fin C.size
  top : Fin C.size
  middle : Fin C.size
  dest : Fin C.size
  bit : Bool
  active : i ∈ D.active
  cheap : D.expense (.input i) ≤ k
  costs : ∀ g ∈ D.readers (.input i), D.expense (.gate g) ≤ k
  all : D.readers (.input i) = {first,second}
  followed : D.exits first ⊆ {q,top}
  follows : (D.exits first).Nonempty
  out : first ≠ D.out
  ne : block ≠ first
  core : D.Pair q bit (.gate block) (.gate partner)
  crown : D.Conducts bit q top
  next : D.Conducts bit top middle
  endsite : dest = q ∨ D.Conducts bit middle dest
  returns : D.Pair second bit (.input i) (.gate dest)
  fan : D.exits first ⊆ {q} ∨ (D.exits q).card ≤ 2

def blocked (D : Frame C A π) (k : ℕ) :=
  D.active.filter fun i => ∃ q, Nonempty (D.Return k i q)

lemma selected_cheap (a : D.heavy k ⊆ Y) (hi : i ∈ D.selected k X Y)
    (hg : g ∈ D.readers (.input i)) : D.expense (.gate g) ≤ k := by
  have hs := safe_reader hi hg
  by_contra! hn
  exact hs.clear.free (a (mem_filter.mpr ⟨hs.live,lt_of_lt_of_le hn (Nat.le_add_right _ _)⟩))

namespace Fork

variable (a : D.Fork k P X Y i j α g r h s t l q u b b)

include a

lemma few : (D.exits q).card ≤ 2 := by
  by_cases he : ∃ v ∈ D.exits q, u ≠ v
  · obtain ⟨v,hv,hn⟩ := he
    rw [a.bottom.two_users a.apex.right hv hn]
    exact card_le_two
  push Not at he
  have hs : D.exits q ⊆ {u} := fun _ h => mem_singleton.mpr (he _ h).symm
  exact (card_le_card hs).trans (by simp)

lemma lower_return (hh : D.heavy k ⊆ Y) (hr : s ∈ D.exits q ∪ D.exits u) :
    j ∈ D.blocked k := by
  have hu := (mem_union.mp hr).resolve_left a.bottom.swap.no_return
  obtain ⟨_,hv⟩ := a.other a.bottom.right a.bottom.second a.bottom.other.choose_spec
  obtain ⟨_,hp⟩ := a.two (a.safe.step hu).clear.mass a.bottom.second.second hu (by simp)
  rw [hp.bit hv] at hp
  have he := a.only_exit a.bottom.right a.bottom.second a.bottom.site.right
  have hj := a.bottom.right
  exact mem_filter.mpr ⟨active_selected hj,q,⟨⟨h,s,g,h,u,u,u,!b,active_selected hj,affordable hj,
    fun _ hg => selected_cheap hh hj hg,a.twins hj a.bottom.second,by simp [he],
    ⟨q,a.bottom.site.right⟩,(safe_reader hj a.bottom.second.first).clear.out,a.bottom.gj,
    a.bottom.site,Or.inr ⟨_,a.apex.swap⟩,Or.inl rfl,Or.inr (Or.inl rfl),hp,Or.inr a.few⟩⟩⟩

lemma upper_return (hh : D.heavy k ⊆ Y) (hr : l ∈ D.exits q ∪ D.exits u) :
    α ∈ D.blocked k := by
  obtain ⟨d,hd,hu⟩ : ∃ d ∈ ({q,u} : Finset _), l ∈ D.exits d := by
    rcases mem_union.mp hr with h|h
    · exact ⟨q,by simp,h⟩
    exact ⟨u,by simp,h⟩
  obtain ⟨_,hv⟩ := a.other a.upper a.third a.entry.choose_spec
  obtain ⟨_,hp⟩ := a.two (safe_reader a.upper a.third.second).clear.mass
    a.third.second hu (by simp)
  rw [hp.bit hv] at hp
  have he := a.only_exit a.upper a.third a.apex.left
  have ne : g ≠ t := fun e => a.diff
    (a.unique a.test a.bottom.left a.upper a.bottom.first (e.symm ▸ a.third))
  exact mem_filter.mpr ⟨active_selected a.upper,q,⟨⟨t,l,g,h,u,u,d,!b,active_selected a.upper,
    affordable a.upper,fun _ hg => selected_cheap hh a.upper hg,a.twins a.upper a.third,
    by simp [he],⟨u,a.apex.left⟩,(safe_reader a.upper a.third.first).clear.out,ne,
    a.bottom.site,Or.inr ⟨_,a.apex.swap⟩,Or.inl rfl,
    (mem_insert.mp hd).imp_right (fun h => Or.inl (mem_singleton.mp h)),hp,Or.inr a.few⟩⟩⟩

lemma clean (hh : D.heavy k ⊆ Y) (hx : D.blocked k ⊆ X) :
    Disjoint (D.exits q ∪ D.exits u) (D.marks (triad i j α)) := by
  by_contra hn
  rcases a.return_cases hn with hr|hr|hr
  · exact unassigned a.bottom.left (hx (a.swap.lower_return hh hr))
  · exact unassigned a.bottom.right (hx (a.lower_return hh hr))
  exact unassigned a.upper (hx (a.upper_return hh hr))

end Fork

end QGCT.Quantum.Residual.Frame
