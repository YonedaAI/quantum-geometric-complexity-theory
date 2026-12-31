module

public import QGCT.Consistency.Capacity

/-!
# A one-sided exclusion interval and the six other neighbors

Choose triples containing their distinguished immediate reader.
The second operand of the reader contributes at most two
primaries. Each of the other two gates contributes at most two
more. Only the forward interval matters when we take the first
eligible coordinate.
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


def halo (D : Finset (Node n)) (u : Bit n) : Finset (Bit n) :=
  if u ∈ basis n then {u} else (D.filter fun g => g.out = u).biUnion Node.args

theorem halo_size (hd : Core D O) (u : Bit n) : (halo D u).card ≤ 2 := by
  unfold halo
  split
  · simp
  apply (contacts _).trans
  have : (D.filter fun g => g.out = u).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨hb,hf⟩ := mem_filter.mp hb
    exact hd.inj ha hb (he.trans hf.symm)
  omega

theorem halo_input (D : Finset (Node n)) (i : Fin n) : halo D (primary i) = {primary i} :=
  ite_eq_left (mem_image_of_mem _ (mem_univ _))

theorem halo_out (hd : Core D O) (hg : g ∈ D) : halo D g.out = g.args := by
  have he : g.out ∉ basis n := fun h => hd.fresh hg (Or.inl h)
  have h : (D.filter fun b => b.out = g.out) = {g} := by
    ext b
    simp only [mem_filter,mem_singleton]
    exact ⟨fun ⟨hb,he⟩ => hd.inj hb hg he, by rintro rfl; exact ⟨hg,rfl⟩⟩
  simp [halo,he,h]

def side (D : Finset (Node n)) (g : Node n) (u : Bit n) :=
  (g.args.erase u).biUnion (halo D)

theorem side_size (hd : Core D O) (hu : u ∈ g.args) : (side D g u).card ≤ 2 := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun v _ => halo_size hd v)).trans
  have := card_args g
  rw [sum_const,smul_eq_mul,card_erase_of_mem hu]
  omega

theorem side_or (hd : Core D O) (hj : primary j ∈ ancestry D g) (u : Bit n) :
    primary j ∈ halo D u ∨ primary j ∈ side D g u := by
  have h : ∃ v ∈ g.args, primary j ∈ halo D v := by
    rcases mem_union.mp hj with h|h
    · exact ⟨primary j,h,by simp [halo_input]⟩
    obtain ⟨b,hb,h⟩ := mem_biUnion.mp h
    obtain ⟨hb,ha⟩ := mem_filter.mp hb
    exact ⟨b.out,ha,(halo_out hd hb).symm ▸ h⟩
  obtain ⟨v,hv,h⟩ := h
  by_cases he : v = u
  · exact Or.inl (he ▸ h)
  exact Or.inr (mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨he,hv⟩,h⟩)

structure CenteredTriple (D : Finset (Node n)) (i : Fin n) (T : Finset (Node n)) : Prop where
  size : T.card = 3
  cover : ∃ g ∈ D, g ∈ T ∧ primary i ∈ g.args ∧ T ⊆ crowd D i g

theorem CenteredTriple.triple (h : CenteredTriple D i T) : Triple D i T := by
  obtain ⟨g,hg,_,hi,ha⟩ := h.cover
  exact ⟨h.size,g,hg,hi,ha⟩

theorem center (h : Triple D i T) : ∃ U, CenteredTriple D i U := by
  obtain ⟨g,hg,hi,ha⟩ := h.cover
  have hm : g ∈ crowd D i g := mem_union_left _ (mem_filter.mpr ⟨hg,hi⟩)
  have hh : 2 ≤ ((crowd D i g).erase g).card := by
    have := card_le_card ha
    rw [h.size] at this
    rw [card_erase_of_mem hm]
    omega
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq hh
  have hn : g ∉ U := fun h => notMem_erase _ _ (hu h)
  refine ⟨insert g U,by rw [card_insert_of_notMem hn,hc],g,hg,mem_insert_self _ _,hi,?_⟩
  exact insert_subset_iff.mpr ⟨hm,hu.trans (erase_subset _ _)⟩

end QGCT.Consistency.Pruning.Observer
