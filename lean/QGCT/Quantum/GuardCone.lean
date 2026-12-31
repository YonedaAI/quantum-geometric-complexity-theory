module

public import QGCT.Quantum.GuardDistance

/-!
# Adding the discarded ordinary descendants of a walk

All honest changes traveling from a mask before a root changes
are confined to a bounded set of gates. A discarded mask is allowed
provisionally. Its set has no possible root exit.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Chart C A} {R : D.Masks k} {Z : R.Anchor} (K : Z.Cut)

variable {g h t : Fin C.size}

open Classical

def fringe (Z : R.Anchor) (t : Fin C.size) :=
  (D.readers (.gate t) \ Z.retained).biUnion R.reach

def cone (g : Fin C.size) :=
  if g ∈ Z.retained then K.line g ∪ (K.line g).biUnion (fringe Z)
  else R.reach g

def route (g t : Fin C.size) : Prop :=
  t ∈ K.cone g ∨ (g ∈ Z.retained ∧ t = K.endpoint g)

def span (k : ℕ) := k*k + (k*k)*(k*(k*k))

lemma fringe_card (ht : t ∈ K.line g) : (fringe Z t).card ≤ k*(k*k) := by
  obtain ⟨_,h₁,h₂⟩ := K.line_info ht
  have hw := Z.light (Z.retained_sub h₁) (fun h => h₂ (K.points_sub h))
  have hcard : (D.readers (.gate t) \ Z.retained).card ≤ k :=
    (card_le_card sdiff_subset).trans (by unfold weight at hw;omega)
  refine (Scope.Masking.Anchors.union_cost ?_).trans (Nat.mul_le_mul_right _ hcard)
  intro p hp
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hp
  exact (Z.sparse p (mem_filter.mp hr).1 hn).le

lemma cone_card (hg : g ∈ D.live) : (K.cone g).card ≤ span k := by
  rw [cone]
  split
  · refine (card_union_le _ _).trans (Nat.add_le_add (K.line_card _) ?_)
    exact (Scope.Masking.Anchors.union_cost fun _ h => K.fringe_card h).trans
      (Nat.mul_le_mul_right _ (K.line_card _))
  rename_i h
  exact (Z.sparse _ hg h).le.trans (Nat.le_add_right _ _)

lemma start (g : Fin C.size) : K.route g g := by
  by_cases h : g ∈ Z.retained
  · by_cases hd : K.distance g = 0
    · exact Or.inr ⟨h,by rw [endpoint,hd,walk]⟩
    left
    rw [cone,ite_eq_left h]
    exact mem_union_left _ (mem_image.mpr ⟨0,mem_range.mpr (Nat.pos_of_ne_zero hd),rfl⟩)
  left
  rw [cone,ite_eq_right h]
  exact mem_filter.mpr ⟨mem_univ _,Relation.ReflTransGen.refl⟩

lemma lost_info {Z : R.Anchor} (hg : g ∈ D.live) (hn : g ∉ Z.retained)
    (ht : t ∈ R.reach g) : t ∈ D.live ∧ t ∉ Z.retained := by
  have h := (mem_filter.mp ht).2
  exact ⟨R.path_live hg h,fun he => hn (R.keep_earlier he h)⟩

lemma cone_info (hg : g ∈ D.live) (ht : t ∈ K.cone g) :
    t ∈ D.live ∧ t ∉ K.roots := by
  suffices h : t ∈ D.live ∧ t ∉ Z.retained ∨ t ∈ K.line g by
    rcases h with ⟨h₁,h₂⟩ | h
    · exact ⟨h₁,fun hr => h₂ (K.root_subset hr)⟩
    exact ⟨Z.retained_sub (K.line_info h).2.1,(K.line_info h).2.2⟩
  rw [cone] at ht
  split at ht
  · rcases mem_union.mp ht with h | h
    · exact Or.inr h
    obtain ⟨_,_,h⟩ := mem_biUnion.mp h
    obtain ⟨_,hp,he⟩ := mem_biUnion.mp h
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hp
    exact Or.inl (lost_info (mem_filter.mp hr).1 hn he)
  exact Or.inl (lost_info hg (by assumption) ht)

lemma cone_light (hg : g ∈ D.live) (ht : t ∈ K.cone g) : D.weight t ≤ k :=
  Z.light (K.cone_info hg ht).1 (fun h => (K.cone_info hg ht).2 (K.points_sub h))

lemma step_route (ht : t ∈ K.cone g) (hs : R.step t h) : K.route g h := by
  by_cases hg : g ∈ Z.retained
  · rw [cone,ite_eq_left hg] at ht
    unfold route
    rw [cone,ite_eq_left hg]
    rcases mem_union.mp ht with ht | ht
    · by_cases hh : h ∈ Z.retained
      · rcases K.line_step ht hs hh with h | h
        · exact Or.inl (mem_union_left _ h)
        · exact Or.inr ⟨hg,h⟩
      exact Or.inl (mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr
        ⟨h,mem_sdiff.mpr ⟨hs.1,hh⟩,mem_filter.mpr ⟨mem_univ _,.refl⟩⟩⟩))
    obtain ⟨p,hp,hh⟩ := mem_biUnion.mp ht
    obtain ⟨q,hq,ht⟩ := mem_biUnion.mp hh
    exact Or.inl (mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr
      ⟨q,hq,mem_filter.mpr ⟨mem_univ _,((mem_filter.mp ht).2).tail hs⟩⟩⟩))
  left
  rw [cone,ite_eq_right hg] at ht ⊢
  exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp ht).2).tail hs⟩

end QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut
