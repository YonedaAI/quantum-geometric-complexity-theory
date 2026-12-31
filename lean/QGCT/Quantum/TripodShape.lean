module

public import QGCT.Quantum.TripodPacking

/-!
# The three leaves and six readers at a terminal

An inner merge takes two distinct direct outputs and the terminal takes a third. The direct readers have one immediate user, so the third reader cannot be one of the first two.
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

lemma leaf_disjoint : Disjoint (leaves A k t y) (users C y) :=
  disjoint_left.mpr fun _ h e =>
    (mem_leaves.mp h).early.not_ge (before (mem_users.mp e)).le

structure Shape (A : Finset (Gain C (arcInputs m))) (k t : ℕ) (y : Fin C.size) where
  mem : y ∈ terminals A k t
  merge : Fin C.size
  first : Fin C.size
  second : Fin C.size
  third : Fin C.size
  double : merge ∈ doubles A k t
  feeds : Feeds C merge y
  x₁ : first ∈ directSet A
  x₂ : second ∈ directSet A
  x₃ : third ∈ directSet A
  e₁ : Feeds C first merge
  e₂ : Feeds C second merge
  e₃ : Feeds C third y
  ne : first ≠ second

theorem shape (hy : y ∈ terminals A k t) : Nonempty (Shape A k t y) := by
  obtain ⟨⟨s,es⟩,⟨h,eh⟩⟩ := (mem_filter.mp (mem_filter.mp hy).1).2
  obtain ⟨dh,ey⟩ := mem_filter.mp eh
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (mem_filter.mp dh).2
  exact ⟨⟨hy,h,p,q,s,dh,ey,(mem_filter.mp hp).1,(mem_filter.mp hq).1,(mem_filter.mp es).1,
    (mem_filter.mp hp).2,(mem_filter.mp hq).2,(mem_filter.mp es).2,ne⟩⟩

namespace Shape

variable (R : Shape A k t y)

lemma base : Base A k t y R.merge := Or.inr ⟨R.double,R.feeds⟩

lemma leaf₁ : Leaf A k t y R.first := ⟨R.x₁,R.merge,R.base,R.e₁⟩
lemma leaf₂ : Leaf A k t y R.second := ⟨R.x₂,R.merge,R.base,R.e₂⟩
lemma leaf₃ : Leaf A k t y R.third := ⟨R.x₃,y,Or.inl rfl,R.e₃⟩

lemma pair : Pair C R.merge (.gate R.first) (.gate R.second) :=
  (open_layer (mem_filter.mp R.double).1).binary.both R.e₁ R.e₂
    (fun e => R.ne (Wire.gate.inj e))

lemma top : Pair C y (.gate R.merge) (.gate R.third) :=
  (open_layer (in_layer R.mem)).binary.both R.feeds R.e₃
    (fun e => double_out R.double (mem_union_left _ ((Wire.gate.inj e).symm ▸ R.x₃)))

lemma one_merge (hd : g ∈ doubles A k t) (e : Feeds C g y) : g = R.merge := by
  rw [Feeds,R.top.args_eq,mem_insert,mem_singleton] at e
  rcases e with e|e
  · exact Wire.gate.inj e
  exact (double_out hd (mem_union_left _ ((Wire.gate.inj e).symm ▸ R.x₃))).elim

lemma leaf_set : leaves A k t y = {R.first,R.second,R.third} := by
  apply Subset.antisymm
  · intro g hg
    obtain ⟨dg,h,e,eh⟩ := mem_leaves.mp hg
    rcases e with rfl|⟨dh,ey⟩
    · rw [Feeds,R.top.args_eq,mem_insert,mem_singleton] at eh
      rcases eh with e|e
      · exact (double_out R.double (mem_union_left _ (Wire.gate.inj e ▸ dg))).elim
      simp [Wire.gate.inj e]
    rw [R.one_merge dh ey,Feeds,R.pair.args_eq,mem_insert,mem_singleton] at eh
    rcases eh with e|e <;> simp [Wire.gate.inj e]
  exact insert_subset (mem_leaves.mpr R.leaf₁) (insert_subset (mem_leaves.mpr R.leaf₂)
    (singleton_subset_iff.mpr (mem_leaves.mpr R.leaf₃)))

include f

lemma third_diff (hg : g ∈ directSet A) (e : Feeds C g R.merge) : g ≠ R.third := by
  intro he
  subst g
  obtain ⟨i,h,ei⟩ := mem_first.mp hg
  exact (before R.feeds).ne (f.seed_sole (retained h) ei R.e₃ _ e)

include R in
lemma leaf_count : (leaves A k t y).card = 3 := by
  have h := R.ne
  have h₁ := R.third_diff f R.x₁ R.e₁
  have h₂ := R.third_diff f R.x₂ R.e₂
  rw [R.leaf_set,card_insert_of_notMem (by simp [h,h₁]),card_pair h₂]

end Shape

end QGCT.Quantum.Tripod
