module

public import QGCT.Consistency.Observe

/-!
# Following a signed path up to the first observable or branch

At each sensitive point, at least one reported wire must change.
Although its identity may vary with the point, a single path
carries all the changes until reaching a branch or report.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning.Observer

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}

variable {O : Finset (Bit n)} {T : Finset (Node n)}

structure Thread (f : Bit n) (O : Finset (Bit n)) (D : Finset (Node n)) (i : Fin n)
    (P : Finset (Bit n)) (v : Bit n) : Prop where
  signed : Signed f i v
  start : primary i ∈ P
  last : v ∈ P
  proper : ∀ u ∈ O, u ∈ P → u = v
  exit : ∀ g ∈ D, g.out ∉ P → ∀ u ∈ g.args, u ∈ P → u = v

variable {P : Finset (Bit n)}

theorem origin (f : Bit n) (D : Finset (Node n)) (i : Fin n) :
    Thread f O D i {primary i} (primary i) :=
  ⟨Signed.input _ _,mem_singleton_self _,mem_singleton_self _,fun _ _ h => mem_singleton.mp h,
    fun _ _ _ _ _ h => mem_singleton.mp h⟩

theorem Thread.crossing (h : Thread f O D i P v) (hf : Produces D O) (hs' : Sees O f) (he : v ∉ O)
    (ha : Alters i x y) (hm : f x ≠ f y) :
    ∃ g ∈ reads D v, g.out ∉ P ∧ g.out x ≠ g.out y := by
  have hi (u) (hu : u ∈ basis n) (hn : u ∉ P) : u x = u y := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact ha.2 j (by rintro rfl; exact hn h.start)
  obtain ⟨w,hw,hh⟩ := hs'.changes hm
  obtain ⟨g,hg,hp,hg',u,hu,hq⟩ := cut (hf w hw)
    (fun he' => he ((h.proper w hw he') ▸ hw)) hi hh
  exact ⟨g,mem_filter.mpr ⟨hg,(h.exit g hg hp u hu hq) ▸ hu⟩,hp,hg'⟩

theorem Thread.advance (h : Thread f O D i P v) (hf : Produces D O) (hs' : Sees O f) (he : v ∉ O)
    (ha : ∃ x, Active f i x) (hg : reads D v = {g}) :
    Thread f O D i (insert g.out P) g.out ∧ g.out ∉ P := by
  have hs (x y) (hx : Alters i x y) (hy : f x ≠ f y) : g.out ∉ P ∧ g.out x ≠ g.out y := by
    obtain ⟨b,hb,hu⟩ := h.crossing hf hs' he hx hy
    rwa [show b = g from mem_singleton.mp (hg ▸ hb)] at hu
  obtain ⟨x,y,hx,hy⟩ := ha
  have hv := (mem_filter.mp (show g ∈ reads D v by simp [hg])).2
  refine ⟨⟨h.signed.advance hv (fun a b h₁ h₂ => (hs a b h₁ h₂).2),
    mem_insert_of_mem h.start,mem_insert_self _ _,
    fun w hw h' => (mem_insert.mp h').resolve_right (fun hv => he ((h.proper w hw hv) ▸ hw)),?_⟩,(hs x y hx hy).1⟩
  intro b hb hn u hu hh
  rcases mem_insert.mp hh with hh|hh
  · exact hh
  have hu' := h.exit b hb (fun hc => hn (mem_insert_of_mem hc)) u hu hh
  have hb' : b ∈ reads D v := mem_filter.mpr ⟨hb,hu' ▸ hu⟩
  rw [hg,mem_singleton] at hb'
  exact (hn (hb'.symm ▸ mem_insert_self _ _)).elim

theorem Thread.exits (h : Thread f O D i P v) (hf : Produces D O) (hs' : Sees O f) (he : v ∉ O)
    (ha : ∃ x, Active f i x) : (reads D v).Nonempty := by
  obtain ⟨x,y,hx,hy⟩ := ha
  obtain ⟨g,hg,_⟩ := h.crossing hf hs' he hx hy
  exact ⟨g,hg⟩

theorem endpoint (hf : Produces D O) (hs' : Sees O f) (hi : i ∈ A) (ha : ∃ x, Active f i x) :
    ∃ v ∈ wires A D, Signed f i v ∧ (v ∈ O ∨ 2 ≤ (reads D v).card) := by
  let sets := (wires A D).powerset.filter fun P => ∃ v, Thread f O D i P v
  have hs : sets.Nonempty := by
    refine ⟨{primary i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ?_),
      primary i,origin f D i⟩⟩
    exact mem_union_left _ (mem_image_of_mem primary hi)
  obtain ⟨P,hP,hm⟩ := exists_max_image sets Finset.card hs
  obtain ⟨hp,v,hv⟩ := mem_filter.mp hP
  have hw := mem_powerset.mp hp
  refine ⟨v,hw hv.last,hv.signed,?_⟩
  by_cases he : v ∈ O
  · exact Or.inl he
  right
  have hn := card_pos.mpr (hv.exits hf hs' he ha)
  by_contra hl
  obtain ⟨g,hg⟩ := card_eq_one.mp (show (reads D v).card = 1 by omega)
  have hd := (mem_filter.mp (show g ∈ reads D v by simp [hg])).1
  obtain ⟨hh,hg'⟩ := hv.advance hf hs' he ha hg
  have hq : insert g.out P ∈ sets := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨?_,hw⟩),_,hh⟩
    exact mem_union_right _ (mem_image_of_mem _ hd)
  have := hm _ hq
  rw [card_insert_of_notMem hg'] at this
  omega

theorem baseline (hD : Core D O) (hs' : Sees O f) (hh : Pairs f A)
    (hs : 2 ≤ A.card) (v : Bit n) (hv : v ∈ wires A D) :
    v ∈ O ∨ 1 ≤ (reads D v).card := by
  by_cases he : v ∈ O
  · exact Or.inl he
  right
  apply card_pos.mpr
  rcases mem_union.mp hv with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (origin _ _ _).exits hD.live hs' he (hh.alive hs hi)
  obtain ⟨g,hg,rfl⟩ := mem_image.mp h
  obtain ⟨b,hb,hu⟩ := hD.used hg he
  exact ⟨b,mem_filter.mpr ⟨hb,hu⟩⟩


end QGCT.Consistency.Pruning.Observer
