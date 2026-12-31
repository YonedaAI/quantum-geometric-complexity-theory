module

public import QGCT.Consistency.Halo

/-!
# At most seven affected primaries per triple

The bound counts the initiating coordinate. Intersecting triples
are excluded by looking only at two levels of operands, without
any constraint on the outdegrees of other wires.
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


def hit (D T : Finset (Node n)) :=
  univ.filter fun i => primary i ∈ T.biUnion (ancestry D)

theorem CenteredTriple.hits (h : CenteredTriple D i T) : i ∈ hit D T := by
  obtain ⟨g,_,hg,_⟩ := h.cover
  exact mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨g,hg,h.triple.ancestor hg⟩⟩

theorem CenteredTriple.hit_le (hd : Core D O) (h : CenteredTriple D i T) :
    (hit D T).card ≤ 7 := by
  obtain ⟨g,hg,hg',hi,ht⟩ := h.cover
  let wire (b : Node n) := if primary i ∈ b.args then primary i else g.out
  let rest (b : Node n) := side D b (wire b)
  let M := insert (primary i) (side D g (primary i))
  have hw (b) (hb : b ∈ T) : wire b ∈ b.args := by
    unfold wire
    split
    · assumption
    rename_i hn
    exact (mem_filter.mp ((mem_union.mp (ht hb)).resolve_left
      (fun h => hn (mem_filter.mp h).2))).2
  have hm (j) (hj : primary j ∈ ancestry D g) : primary j ∈ M := by
    have := side_or hd hj (primary i)
    rw [halo_input,mem_singleton] at this
    exact mem_insert.mpr this
  have huv : (hit D T).image primary ⊆ M ∪ (T.erase g).biUnion rest := by
    apply image_subset_iff.mpr
    intro j hj
    obtain ⟨b,hb,ha⟩ := mem_biUnion.mp (mem_filter.mp hj).2
    by_cases he : b = g
    · exact mem_union_left _ (hm j (he ▸ ha))
    rcases side_or hd ha (wire b) with hh|hh
    · apply mem_union_left
      unfold wire at hh
      split at hh
      · rw [halo_input,mem_singleton] at hh
        exact mem_insert.mpr (Or.inl hh)
      rw [halo_out hd hg] at hh
      exact hm j (mem_union_left _ hh)
    exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨he,hb⟩,hh⟩)
  have h₁ : M.card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (side_size hd hi) 1)
  have h₂ : ((T.erase g).biUnion rest).card ≤ 4 := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun b hb => side_size hd (hw b (mem_erase.mp hb).2))).trans
    rw [sum_const,smul_eq_mul,card_erase_of_mem hg',h.size]
  have h₃ := (card_le_card huv).trans (card_union_le _ _)
  rw [card_image_of_injective _ (primary_injective n)] at h₃
  omega

def band (r : ℕ) (i : Fin n) := univ.filter fun j : Fin n => i.val < j.val ∧ j.val ≤ i.val+r

theorem band_size (r : ℕ) (i : Fin n) : (band r i).card ≤ r := by
  have hh : (band r i).image Fin.val ⊆ Ioc i.val (i.val+r) :=
    image_subset_iff.mpr fun _ h => mem_Ioc.mpr (mem_filter.mp h).2
  have hb := card_le_card hh
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ioc] at hb
  omega

end QGCT.Consistency.Pruning.Observer
