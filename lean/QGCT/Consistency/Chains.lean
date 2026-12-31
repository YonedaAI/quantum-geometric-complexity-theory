module

public import QGCT.Consistency.Reports

/-!
# Hidden two-gate paths

The two dedicated gates of an eligible input without a
removable triple cannot consume a terminal wire, even one
carrying the very same variable. The latter case uses an
acyclic cut from the primary through its unique readers.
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


structure Chain (D : Finset (Node n)) (O : Finset (Bit n)) (f : Bit n)
    (i : Fin n) (g h : Node n) : Prop extends Deep D f i g h where
  hidden : primary i ∉ O
  mid : g.out ∉ O
  left : reads D (primary i) = {g}
  right : reads D g.out = {h}

theorem classify (hD : Core D O) (hs' : Sees O f) (hi : Eligible D O i)
    (ha : ∃ x, Active f i x) :
    (∃ T, Triple D i T) ∨ ∃ g h, Chain D O f i g h := by
  obtain ⟨he,g,hg',hu,hh⟩ := hi
  have hg : g ∈ reads D (primary i) := mem_filter.mpr ⟨hg',hu⟩
  obtain ⟨b,hb,hw⟩ := hD.used hg' hh
  have hb' : b ∈ reads D g.out := mem_filter.mpr ⟨hb,hw⟩
  by_cases hC : 3 ≤ (crowd D i g).card
  · obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hC
    exact Or.inl ⟨T,hc,g,hg',hu,ht⟩
  right
  have hd : Disjoint (reads D (primary i)) (reads D g.out) := by
    apply disjoint_left.mpr
    intro h hr hr'
    obtain ⟨hh,hv⟩ := mem_filter.mp hr
    exact hD.no_adjacent (mem_image_of_mem _ (mem_univ _)) hg' hh hu hv (mem_filter.mp hr').2
  rw [crowd,card_union_of_disjoint hd] at hC
  have := card_pos.mpr (show (reads D (primary i)).Nonempty from ⟨g,hg⟩)
  have := card_pos.mpr (show (reads D g.out).Nonempty from ⟨b,hb'⟩)
  have h₁ : reads D (primary i) = {g} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hg) (by rw [card_singleton]; omega)).symm
  have h₂ : reads D g.out = {b} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb') (by rw [card_singleton]; omega)).symm
  have h₃ := ((origin _ _ _).advance hD.live hs' he ha h₁).1
  exact ⟨g,b,⟨hg',hb,hw,h₃.signed,(h₃.advance hD.live hs' hh ha h₂).1.signed⟩,he,hh,h₁,h₂⟩


theorem Thread.no_prior {P : Finset (Bit n)} (ha : Thread f O D i P u)
    (hd : Core D O) (hg : reads D u = {g})
    (hv : Signed f i v) (hn : v ∉ P) (hx : ∃ x, Active f i x) :
    v ∉ g.args := by
  intro h
  obtain ⟨x,y,hxy,hm⟩ := hx
  have hi (b) (hb : b ∈ basis n) (hn : b ∉ P) : b x = b y := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact hxy.2 j (by rintro rfl; exact hn ha.start)
  have hg' := (mem_filter.mp (show g ∈ reads D u by simp [hg])).1
  obtain ⟨a,hh,hp,_,w,hw,hq⟩ := cut (hd.args hg' h) hn hi (hv.changes hxy hm)
  obtain ⟨hne,hh⟩ := mem_erase.mp hh
  have hv' : a ∈ reads D u := mem_filter.mpr ⟨hh,(ha.exit a hh hp w hw hq) ▸ hw⟩
  exact hne (mem_singleton.mp (hg ▸ hv'))

theorem Chain.avoid (hc : Chain D O f i g h) (hd : Core D O) (hs : Sees O f)
    (hv : Signed f i v) (ht : Terminal D O v) (hx : ∃ x, Active f i x) :
    v ∉ g.args ∧ v ∉ h.args := by
  have hn : v ≠ primary i := by
    rintro rfl
    have := ht.resolve_left hc.hidden
    simp [hc.left] at this
  have hm : v ≠ g.out := by
    rintro rfl
    have := ht.resolve_left hc.mid
    simp [hc.right] at this
  have he := (origin _ _ _).advance hd.live hs hc.hidden hx hc.left
  exact ⟨(origin _ _ _).no_prior hd hc.left hv (by simp [hn]) hx,
    he.1.no_prior hd hc.right hv (by simp [hn,hm]) hx⟩

end QGCT.Consistency.Pruning.Observer
