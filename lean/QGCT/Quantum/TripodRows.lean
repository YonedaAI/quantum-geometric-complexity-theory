module

public import QGCT.Quantum.TripodShape

/-!
# Distinct labels and exposed readers

Exactly three selected labels occur at a terminal. At most three of their six reader gates can be immediate users of the terminal, and there must be at least two users in total.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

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

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}

variable (ht : 2*(k+1)^t+2 < m)

include f hc ht in
lemma unique_leaf (hy : y ∈ terminals A k t) (si : i ∈ selected A)
    (hg : Leaf A k t y g) (hr : Leaf A k t y r) (eg : Reads C i g) (er : Reads C i r) :
    g = r := by
  obtain ⟨h,hh,eh⟩ := hg.2
  obtain ⟨p,hp,ep⟩ := hr.2
  exact inner_unique f hc ht si eg er eh ep (hh.inside hy) (hp.inside hy)

include f hc ht in
lemma select_leaves (hy : y ∈ terminals A k t) :
    ∃ v : ↥(leaves A k t y) → Fin (m*m),
      (∀ a, v a ∈ selected A ∧ Reads C (v a) a.val) ∧
      Function.Injective v ∧ univ.image v = owners A k t y := by
  choose v hv he using fun a : ↥(leaves A k t y) => mem_first.mp (mem_leaves.mp a.property).1
  refine ⟨v,fun a => ⟨hv a,he a⟩,?_,?_⟩
  · intro a b e
    exact Subtype.ext (unique_leaf f hc ht hy (hv a) (mem_leaves.mp a.property)
      (mem_leaves.mp b.property) (he a) (e.symm ▸ he b))
  apply Subset.antisymm
  · exact image_subset_iff.mpr fun a _ =>
      mem_owners.mpr ⟨hv a,a.val,mem_leaves.mp a.property,he a⟩
  intro i hi
  obtain ⟨si,g,hg,ei⟩ := mem_owners.mp hi
  let a : ↥(leaves A k t y) := ⟨g,mem_leaves.mpr hg⟩
  exact mem_image.mpr ⟨a,mem_univ _,(independent f).distinct _ (hv a) _ si _ (he a) ei⟩

include f hc ht in
lemma owners_size (hy : y ∈ terminals A k t) : (owners A k t y).card = 3 := by
  obtain ⟨v,_,hi,he⟩ := select_leaves f hc ht hy
  obtain ⟨R⟩ := shape hy
  rw [← he,card_image_of_injective _ hi,card_univ,Fintype.card_coe,R.leaf_count f]

include f in
lemma reader_count (si : i ∈ selected A) : (readers C (.input i)).card = 2 := by
  obtain ⟨p,q,ne,ep,eq⟩ := (retained si).pair
  have he : readers C (.input i) = {p,q} := by
    ext g
    simp only [readers,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    refine ⟨fun h => f.seed_double (retained si) ep eq ne h,?_⟩
    rintro (rfl|rfl)
    · exact ep
    exact eq
  rw [he,card_pair ne]

include f hc ht in
lemma rows_size (hy : y ∈ terminals A k t) : (rows A k t y).card = 6 := by
  have hd : Set.PairwiseDisjoint (↑(owners A k t y))
      (fun i => readers C (.input i)) := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ h e => ne ((independent f).distinct
      _ (mem_owners.mp hi).1 _ (mem_owners.mp hj).1 _
      (mem_filter.mp h).2 (mem_filter.mp e).2)
  rw [rows,Ports.first,card_biUnion hd]
  exact (sum_congr rfl (fun i hi => reader_count f (mem_owners.mp hi).1)).trans
    (by simp [owners_size f hc ht hy])

def external (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y : Fin C.size) :=
  users C y \ rows A k t y

include f hc ht in
lemma user_bound (hy : y ∈ terminals A k t) (hx : (external A k t y).card ≤ 1) :
    (users C y).card ≤ 4 := by
  obtain ⟨R⟩ := shape hy
  have hs : rows A k t y ∪ users C y = rows A k t y ∪ external A k t y :=
    (union_sdiff_self_eq_union).symm
  have hr := rows_size f hc ht hy
  have hl := R.leaf_count f
  have h : (leaves A k t y).card+(users C y).card ≤
      (rows A k t y).card+(external A k t y).card := by
    rw [← card_union_of_disjoint leaf_disjoint]
    exact (card_le_card (union_subset_union_left leaves_rows)).trans
      (hs ▸ card_union_le _ _)
  omega

lemma reserved_user (hy : y ∈ terminals A k t) (e : Feeds C y g) : g ∈ reserved A :=
  (mem_filter.mp hy).2 (mem_users.mpr e)

lemma user_claim (e : Feeds C y g) : Claim A k t y g :=
  Or.inr ⟨.gate y,e,Or.inl rfl⟩

include f in
lemma two_users (hy : y ∈ terminals A k t) : 2 ≤ (users C y).card := by
  have ho := open_layer (in_layer hy)
  obtain ⟨g,e⟩ := ho.next f.normal
  obtain ⟨i,a⟩ := Reclaim.arm f (reserved_user hy e)
  by_contra! hn
  have hu : (users C y).card ≤ 1 := by omega
  exact a.no_private e (fun r er => card_le_one.mp hu
    _ (mem_users.mpr er) _ (mem_users.mpr e)) ho

end QGCT.Quantum.Tripod
