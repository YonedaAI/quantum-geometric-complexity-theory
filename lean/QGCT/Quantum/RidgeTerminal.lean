module

public import QGCT.Quantum.RidgeLinks

/-!
# Two adjacent paired exits create a screened input
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h q u v : Fin C.size} {w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {d e : ℕ} {U V : Finset (Fin C.size)} {r t l : Fin C.size}

open scoped Classical

/-- All nondirect sites of V exit through two readers at a common terminal. -/
def TerminalPair (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y U V : Finset (Fin C.size)) :=
  U.card ≤ 5 ∧ V.card ≤ 4 ∧ (∀ g ∈ V, D.Clear Y g) ∧
    ∃ v ∈ V, (∀ g ∈ V, g ≤ v) ∧ ∃ j ∈ D.doubles k X Y,
      D.readers (.input j) ⊆ D.exits v ∧
      ∀ g ∈ V, D.exits g ⊆ (U ∪ V) ∪ D.readers (.input j)

lemma TerminalPair.credit (a : D.TerminalPair k X Y U V) :
    1 ≤ (D.outgoing k X Y V).card := by
  obtain ⟨_,_,hc,v,hv,_,i,hi,he,_⟩ := a
  exact card_pos.mpr ⟨_,mem_filter.mpr ⟨hi,v,hv,hc _ hv,he⟩⟩

lemma selected_avoids (hi : i ∈ D.selected k X Y) : i ∉ X :=
  fun h => (mem_sdiff.mp hi).2 (mem_union_left _ (mem_union_left _ h))

theorem Basin.adjacent (a : D.Basin k P X Y U V) (ht : D.TerminalPair k X Y U V)
    (hi : i ∈ D.incoming k X Y U) :
    ∃ j ∉ X, ∃ v ∉ Y, Nonempty (D.Interlock k 9 i j v) := by
  obtain ⟨h₀,hn,hc,t,ht,hm,j,hj,hj',hs⟩ := ht
  obtain ⟨he,hi⟩ := mem_inter.mp hi
  obtain ⟨hi,v,_,hv,hr⟩ := mem_filter.mp hi
  obtain ⟨_,g,hg,hg'⟩ := mem_filter.mp he
  obtain ⟨h,hh⟩ := twins_of_double hi hg'
  have hi₀ := (mem_sdiff.mp hi).1
  have hj₀ := (mem_sdiff.mp hj).1
  have hleft : ∀ q ∈ D.readers (.input i), v < q := fun _ h => exit_lt (hr h)
  have hright : ∀ q ∈ D.readers (.input j), t < q := fun _ h => exit_lt (hj' h)
  have hgt := a.early hm hg
  have hvt := (hleft _ hg').trans hgt
  have ne : i ≠ j := fun e => hgt.not_ge (hright _ (e ▸ hg')).le
  obtain ⟨q,hq⟩ := a.receives hj₀
  obtain ⟨r,hq'⟩ := twins_of_double hj hq
  obtain ⟨b,hb⟩ := a.toRules.two (safe_reader hi₀ hh.second).clear.mass
    hh.second (hr hh.second) (by simp)
  obtain ⟨c,hu⟩ := a.toRules.two (safe_reader hj₀ hq).clear.mass hq (hj' hq) (by simp)
  obtain ⟨d,hd⟩ := a.toRules.two (safe_reader hj₀ hq'.second).clear.mass
    hq'.second (hj' hq'.second) (by simp)
  have hj₁ := a.twins hj₀ hq'
  have hi₁ := a.twins hi₀ hh
  refine ⟨j,selected_avoids hj₀,v,hv.free,⟨⟨U ∪ V,h,q,r,t,b,c,d,
    insert_subset (active_selected hi₀) (singleton_subset_iff.mpr (active_selected hj₀)),
    ?_,?_,(card_union_le _ _).trans (by omega),ne,?_,hright,hb,hu,hd,?_,?_,?_,hv.mass⟩⟩⟩
  · intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact affordable hi₀
    exact affordable hj₀
  · intro u hu'
    rcases mem_union.mp hu' with e|e
    · obtain ⟨_,hi,_,hr⟩ := front (a.direct e)
      exact selected_cheap a.heavy hi hr.first
    by_contra! h
    exact (hc _ e).free (a.heavy (mem_filter.mpr ⟨(mem_sdiff.mp (a.middle e)).1,
      h.trans_le (Nat.le_add_right _ _)⟩))
  · intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact hleft
    exact fun _ h => hvt.trans (hright _ h)
  · intro u hu'
    simp only [marks,biUnion_insert,singleton_biUnion,hi₁,hj₁,mem_insert,mem_union,
      mem_singleton] at hu' ⊢
    exact hu'.elim (fun h' => h'.elim (fun e => Or.inl (Or.inl (e.symm ▸ hg)))
      (fun e => Or.inr (Or.inl e))) (fun h' => Or.inr (Or.inr h'))
  · intro u hu' w hw
    rcases mem_union.mp hu' with h'|h'
    · exact mem_union_left _ (mem_union_right _ (a.users _ h' hw))
    have he := hs _ h' hw
    rw [hj₁] at he
    exact (mem_union.mp he).elim (fun h => mem_union_left _ h)
      (fun h => mem_union_right _ (mem_insert_of_mem h))
  intro he
  rcases mem_union.mp he with he|he
  · exact (safe_front (a.direct he)).clear.out rfl
  exact (hc _ he).out rfl

theorem Basin.no_incoming (a : D.Basin k P X Y U V) (ht : D.TerminalPair k X Y U V)
    (h : D.NoInterlock k X Y) : (D.incoming k X Y U).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨j,hj,v,hv,⟨e⟩⟩ := a.adjacent ht hi
  exact h (selected_avoids (mem_sdiff.mp (outgoing_sub (mem_inter.mp hi).2)).1) hj hv e

end QGCT.Quantum.Residual.Frame
