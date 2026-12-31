module

public import QGCT.Quantum.GroveCount

/-!
# Disjoint reader cores for saturated components of arbitrary bounded size
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Grove

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

open QGCT.Quantum.Tripod (inner open_layer Preset Redundant)
open QGCT.Quantum.Basin (block peaks links piece_sub connected joined
  separate unique same in_layer not_reserved Leaf Owner Core leaves owners rows
  mem_leaves mem_owners rows_core rows_direct leaves_rows)

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

lemma filled (hy : y ∈ terminals A k t) (hg : g ∈ block A k t y) :
    (slots C (directSet A ∪ block A k t y) g).card = 2 := by
  let H := block A k t y
  let D := directSet A
  have h₀ : 2*H.card ≤ links C (D ∪ H) H := by
    have hd : Disjoint D H :=
      disjoint_left.mpr fun _ h e => not_reserved e (mem_union_left _ h)
    have he : links C (D ∪ H) H = links C D H + links C H H := by
      rw [links,links,links,← sum_add_distrib]
      apply sum_congr rfl
      intro r hr
      rw [slots,slots,slots,filter_union,
        card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]
    rw [he]
    have := (mem_filter.mp hy).2.1
    have hc := connected (mem_filter.mp (top hy)).1
    change H.card ≤ links C H H + 1 at hc
    change links C D H = H.card+1 at this
    omega
  by_contra hne
  have h₁ : links C (D ∪ H) H < ∑ _g ∈ H, 2 :=
    sum_lt_sum (fun _ _ => slot_bound _ _) ⟨g,hg,lt_of_le_of_ne (slot_bound _ _) hne⟩
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm H.card] at h₁
  exact h₁.not_ge h₀

lemma both (hy : y ∈ terminals A k t) (hg : g ∈ block A k t y) :
    ∃ a ∈ directSet A ∪ block A k t y, ∃ b ∈ directSet A ∪ block A k t y,
      Feeds C a g ∧ Feeds C b g ∧ Pair C g (.gate a) (.gate b) := by
  obtain ⟨a,ha,b,hb,e⟩ := one_lt_card.mp ((filled hy hg).symm ▸ (by decide : 1 < 2))
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  exact ⟨a,ha,b,hb,ea,eb,(Tripod.open_layer (in_layer hg)).binary.both ea eb
    (fun he => e (Wire.gate.inj he))⟩

include f in
lemma leaf_count (hy : y ∈ terminals A k t) :
    (leaves A k t y).card = (block A k t y).card+1 := by
  have eq : leaves A k t y = (block A k t y).biUnion (slots C (directSet A)) := by
    ext g
    simp only [mem_leaves,Leaf,mem_biUnion,slots,mem_filter,Feeds]
    grind
  have hs : Set.PairwiseDisjoint (↑(block A k t y)) (slots C (directSet A)) := by
    intro g _ h _ ne
    refine disjoint_left.mpr ?_
    intro r hr hr'
    obtain ⟨i,hi,ei⟩ := mem_first.mp (mem_filter.mp hr).1
    exact ne (f.seed_sole (retained hi) ei (mem_filter.mp hr').2 g (mem_filter.mp hr).2)
  rw [eq,card_biUnion hs]
  exact (mem_filter.mp hy).2.1

include f hc ht in
lemma owners_size (hy : y ∈ terminals A k t) : (owners A k t y).card = (block A k t y).card+1 := by
  obtain ⟨v,_,hi,he⟩ := Basin.select_leaves (k:=k) (t:=t) f hc ht y
  rw [← he,card_image_of_injective _ hi,card_univ,Fintype.card_coe,leaf_count f hy]

include f hc ht in
lemma rows_size (hy : y ∈ terminals A k t) : (rows A k t y).card = 2*((block A k t y).card+1) := by
  have hd : Set.PairwiseDisjoint (↑(owners A k t y))
      (fun i => readers C (.input i)) := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ h e => ne ((independent f).distinct
      _ (mem_owners.mp hi).1 _ (mem_owners.mp hj).1 _
      (mem_filter.mp h).2 (mem_filter.mp e).2)
  rw [rows,Ports.first,card_biUnion hd]
  exact (sum_congr rfl (fun i hi => Tripod.reader_count f (mem_owners.mp hi).1)).trans
    (by simp [owners_size f hc ht hy,mul_comm])

include f hc ht in
lemma owner_unique (hy : y ∈ terminals A k t) (hz : z ∈ terminals A k t)
    (a : Owner A k t y i) (b : Owner A k t z i) : y = z := by
  obtain ⟨si,g,⟨_,h,hh,eh⟩,eg⟩ := a
  obtain ⟨_,r,⟨_,p,hp,ep⟩,er⟩ := b
  obtain rfl := Tripod.inner_unique f hc ht si eg er eh ep (in_layer hh) (in_layer hp)
  obtain rfl := f.seed_sole (retained si) eg ep _ eh
  exact unique (top hy) (top hz) hh hp

include f hc ht in
theorem core_unique (hy : y ∈ terminals A k t) (hz : z ∈ terminals A k t)
    (a : Core A k t y g) (b : Core A k t z g) : y = z := by
  rcases a with a|⟨i,a,ei⟩ <;> rcases b with b|⟨j,b,ej⟩
  · exact unique (top hy) (top hz) a b
  · exact (not_reserved a (mem_union_left _ (mem_first.mpr ⟨j,b.1,ej⟩))).elim
  · exact (not_reserved b (mem_union_left _ (mem_first.mpr ⟨i,a.1,ei⟩))).elim
  obtain rfl := (independent f).distinct _ a.1 _ b.1 _ ei ej
  exact owner_unique f hc ht hy hz a b


end QGCT.Quantum.Grove
