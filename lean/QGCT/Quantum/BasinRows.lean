module

public import QGCT.Quantum.BasinSource

/-!
# Reader pairs entering a saturated block
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Basin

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

open QGCT.Quantum.Tripod (inner)

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

def leaves (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y : Fin C.size) :=
  univ.filter (Leaf A k t y)

def owners (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y : Fin C.size) :=
  univ.filter (Owner A k t y)

def rows (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y : Fin C.size) :=
  first C (owners A k t y)

@[simp] lemma mem_leaves : g ∈ leaves A k t y ↔ Leaf A k t y g :=
  mem_filter.trans (and_iff_right (mem_univ _))

@[simp] lemma mem_owners : i ∈ owners A k t y ↔ Owner A k t y i :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma rows_core (hg : g ∈ rows A k t y) : Core A k t y g := by
  obtain ⟨i,hi,ei⟩ := mem_first.mp hg
  exact Or.inr ⟨i,mem_owners.mp hi,ei⟩

lemma rows_direct : rows A k t y ⊆ directSet A := by
  intro g hg
  obtain ⟨i,hi,ei⟩ := mem_first.mp hg
  exact mem_first.mpr ⟨i,(mem_owners.mp hi).1,ei⟩

lemma leaves_rows : leaves A k t y ⊆ rows A k t y := by
  intro g hg
  obtain ⟨i,hi,ei⟩ := mem_first.mp (mem_leaves.mp hg).1
  exact mem_first.mpr ⟨i,mem_owners.mpr ⟨hi,g,mem_leaves.mp hg,ei⟩,ei⟩

lemma leaf_disjoint (hy : y ∈ terminals A k t) : Disjoint (leaves A k t y) (users C y) :=
  disjoint_left.mpr fun _ h e =>
    ((mem_leaves.mp h).early hy).not_ge (before (mem_users.mp e)).le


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
  exact (full hy).1

include f hc ht in
lemma unique_leaf (si : i ∈ selected A)
    (hg : Leaf A k t y g) (hr : Leaf A k t y r) (eg : Reads C i g) (er : Reads C i r) :
    g = r := by
  obtain ⟨h,hh,eh⟩ := hg.2
  obtain ⟨p,hp,ep⟩ := hr.2
  exact Tripod.inner_unique f hc ht si eg er eh ep (in_layer hh) (in_layer hp)

include f hc ht in
lemma select_leaves (y : Fin C.size) :
    ∃ v : ↥(leaves A k t y) → Fin (m*m),
      (∀ a, v a ∈ selected A ∧ Reads C (v a) a.val) ∧
      Function.Injective v ∧ univ.image v = owners A k t y := by
  choose v hv he using fun a : ↥(leaves A k t y) => mem_first.mp (mem_leaves.mp a.property).1
  refine ⟨v,fun a => ⟨hv a,he a⟩,?_,?_⟩
  · intro a b e
    exact Subtype.ext (unique_leaf f hc ht (hv a) (mem_leaves.mp a.property)
      (mem_leaves.mp b.property) (he a) (e.symm ▸ he b))
  apply Subset.antisymm
  · exact image_subset_iff.mpr fun a _ =>
      mem_owners.mpr ⟨hv a,a.val,mem_leaves.mp a.property,he a⟩
  intro i hi
  obtain ⟨si,g,hg,ei⟩ := mem_owners.mp hi
  let a : ↥(leaves A k t y) := ⟨g,mem_leaves.mpr hg⟩
  exact mem_image.mpr ⟨a,mem_univ _,(independent f).distinct _ (hv a) _ si _ (he a) ei⟩

include f hc ht in
lemma owners_size (hy : y ∈ terminals A k t) : (owners A k t y).card = (block A k t y).card+1 := by
  obtain ⟨v,_,hi,he⟩ := select_leaves (k:=k) (t:=t) f hc ht y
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

def external (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y : Fin C.size) :=
  users C y \ rows A k t y

include f hc ht in
lemma user_bound (hy : y ∈ terminals A k t) (hx : (external A k t y).card ≤ 1) :
    (users C y).card ≤ 6 := by
  have := (full hy).2
  have hs : rows A k t y ∪ users C y = rows A k t y ∪ external A k t y :=
    (union_sdiff_self_eq_union).symm
  have hr := rows_size f hc ht hy
  have hl := leaf_count f hy
  have h : (leaves A k t y).card+(users C y).card ≤
      (rows A k t y).card+(external A k t y).card := by
    rw [← card_union_of_disjoint (leaf_disjoint hy)]
    exact (card_le_card (union_subset_union_left leaves_rows)).trans
      (hs ▸ card_union_le _ _)
  omega

lemma user_claim (e : Feeds C y g) : Claim A k t y g :=
  Or.inr ⟨.gate y,e,Or.inl rfl⟩

end QGCT.Quantum.Basin
