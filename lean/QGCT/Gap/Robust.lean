module

public import QGCT.Gap.Signed

/-!
# Eight binary gates for six robust inputs

With seven binary gates there are at most two forks. Both are primary
inputs by the first-gate lemma. Each of the four remaining inputs then
has a distinct parent gate and a distinct companion gate supplying the
other operand. These two families are disjoint. Otherwise fixing one of
the four inputs disables another one. This already needs eight gates,
even with free signs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Cslib Finset

variable {I : Vertices} {P : Net I signed} {u v x y z r : Bit}

structure Branch (P : Net I signed) (u z y : Bit) : Prop where
  source : u ∈ I
  parent : P.Unique u z
  companion : y ∈ P.gates
  pair : P.args z = {u,y}
  gate : signed z u y

theorem Branch.edge (h : Branch P u z y) : y ∈ P.args z := by simp [h.pair]

theorem Robust.branch (h : Robust I r) (ht : P.Used r) (hr : r ∈ P.gates)
    (hu : u ∈ I \ P.forks) : ∃ z y, Branch P u z y := by
  obtain ⟨hi,hf⟩ := mem_sdiff.mp hu
  obtain ⟨z,hz⟩ := ht.parent (P.inp hi) (fun he => P.fresh r hr (he ▸ hi))
  have he := Net.unique_of_not_fork hz hf
  obtain ⟨y,hne,ha,hg⟩ := Net.signed_args he.gate he.edge
  have hy : y ∈ P.all := P.source he.gate (by simp [ha])
  exact ⟨z,y,hi,he,(P.mem_all.mp hy).resolve_left
    (fun hm => hf (h.gate_input ht.toTrimmed hi hm hne he.gate ha hg)),ha,hg⟩

theorem Branch.same_parent {w : Bit} (h : Branch P u z y) (k : Branch P v z w) : u = v := by
  have hv := k.parent.edge
  rw [h.pair, mem_insert, mem_singleton] at hv
  exact (hv.resolve_right (fun he => P.fresh y h.companion (he ▸ k.source))).symm

theorem Branch.single_companion (h : Branch P u z y) (hf : P.forks ⊆ I) : P.Unique y z :=
  Net.unique_of_not_fork (Net.mem_users.mpr ⟨h.parent.gate,h.edge⟩)
    (fun he => P.fresh _ h.companion (hf he))

theorem Branch.same_companion (h : Branch P u z y) (k : Branch P v x y) (hf : P.forks ⊆ I) :
    u = v := by
  have he := (h.single_companion hf).only x k.parent.gate k.edge
  subst x
  exact h.same_parent k

theorem Branch.separate {w : Bit} (h : Branch P u z y) (k : Branch P v y w)
    (hr : Robust I r) (ht : P.Trimmed r) (hf : P.forks ⊆ I) : False := by
  have hne : v ≠ u := by
    intro he
    subst v
    have hz := h.parent.only _ k.parent.gate k.parent.edge
    exact (P.lower h.parent.gate h.edge).ne (congrArg P.rank hz)
  obtain ⟨b,hb⟩ := signed_blocker (signed_swap h.gate)
  obtain ⟨s,t,hh,hs,ht'⟩ := hr v k.source u h.source hne b
  have h₁ := (Net.Corridor.beginAt P k.source).step k.parent
  have h₂ := (h₁.step (h.single_companion hf)).root ht (hh.origin P) hh.1
  exact h₂ (hb s t hs ht')

theorem Robust.branch_count (h : Robust I r) (ht : P.Used r) (hr : r ∈ P.gates)
    (hf : P.forks ⊆ I) : 2 * (I \ P.forks).card ≤ P.gates.card := by
  choose! z y hb using fun u hu => h.branch (u := u) ht hr hu
  let L := I \ P.forks
  have hz : Set.InjOn z (L : Set Bit) := by
    intro u hu v hv he
    have hu' := hb u hu
    rw [he] at hu'
    exact hu'.same_parent (hb v hv)
  have hy : Set.InjOn y (L : Set Bit) := by
    intro u hu v hv he
    have hu' := hb u hu
    rw [he] at hu'
    exact hu'.same_companion (hb v hv) hf
  have hd : Disjoint (L.image z) (L.image y) := by
    apply disjoint_left.mpr
    intro a ha ha'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,he⟩ := mem_image.mp ha'
    have hv' := hb v hv
    rw [he] at hv'
    exact hv'.separate (hb u hu) h ht.toTrimmed hf
  have hs : L.image z ∪ L.image y ⊆ P.gates := by
    intro a ha
    rcases mem_union.mp ha with hm | hm
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
      exact (hb u hu).parent.gate
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
      exact (hb u hu).companion
  have hu := card_le_card hs
  rw [card_union_of_disjoint hd, card_image_iff.mpr hz, card_image_iff.mpr hy] at hu
  rw [two_mul]
  exact hu

theorem Robust.six (h : Robust I r) (hi : I.card = 6) (ht : P.Used r) (hr : r ∈ P.gates) :
    8 ≤ P.gates.card := by
  by_contra! hl
  have hf := ht.fork_bound
  have hh := h.two_forks ht.toTrimmed hr
  have he : I ∩ P.forks = P.forks :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  have hs : P.forks ⊆ I := inter_eq_right.mp he
  have hm := h.branch_count ht hr hs
  rw [card_sdiff_of_subset hs] at hm
  omega

end QGCT.Gap
