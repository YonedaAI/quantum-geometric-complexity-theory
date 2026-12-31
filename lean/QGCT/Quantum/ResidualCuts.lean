module

public import QGCT.Quantum.ResidualPaths

/-!
# A sparse cut and its local cones

Cut the retained walks at forks, anchors and a sparse cover of
long unary runs. These are the purely combinatorial steps of
Guard.Walk through Guard.Cone on the residual graph.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame.Masks.Anchor

variable {n k P : ℕ} {π : BitString n → Prop} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Frame C A π} {R : D.Masks k} (Z : R.Anchor)

variable {g h t : Fin C.size}

def advance (g : Fin C.size) :=
  if h : g ∈ Z.retained ∧ g ∉ Z.stops then
    (card_eq_one.mp (Z.next_unique h.1 h.2)).choose else g

lemma next_eq (hg : g ∈ Z.retained) (hn : g ∉ Z.stops) :
    Z.nexts g = {Z.advance g} := by
  rw [advance,dite_eq_left ⟨hg,hn⟩]
  exact (card_eq_one.mp (Z.next_unique hg hn)).choose_spec

lemma step_advance (hg : g ∈ Z.retained) (hn : g ∉ Z.stops) :
    R.step g (Z.advance g) ∧ Z.advance g ∈ Z.retained :=
  Z.mem_nexts.mp (by rw [Z.next_eq hg hn];exact mem_singleton_self _)

def walk (g : Fin C.size) : ℕ → Fin C.size
  | 0 => g
  | d+1 => Z.advance (walk g d)

lemma walk_kept (hg : g ∈ Z.retained) (d : ℕ) : Z.walk g d ∈ Z.retained := by
  induction d with
  | zero => exact hg
  | succ d hd =>
    rw [walk]
    by_cases hs : Z.walk g d ∈ Z.stops
    · simp [advance,hs,hd]
    exact (Z.step_advance hd hs).2

lemma walk_strict (hg : g ∈ Z.retained) {d : ℕ}
    (hu : ∀ i < d, Z.walk g i ∉ Z.stops)
    (i j : ℕ) (hi : i < j) (hj : j ≤ d) : Z.walk g i < Z.walk g j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := (R.step_info (Z.step_advance (Z.walk_kept hg j) (hu _ hj)).1).2.1
    rw [walk]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | hlt
    · exact h
    exact (ih hlt (by omega)).trans h

def history (g : Fin C.size) := (range (k*k)).image (Z.walk g)

lemma history_card (hg : g ∈ Z.retained)
    (h : ∀ i < k*k, Z.walk g i ∉ Z.stops) : (Z.history g).card = k*k := by
  have hinj : Set.InjOn (Z.walk g) ↑(range (k*k)) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hlt | hlt | hlt
    · exact ((Z.walk_strict hg h i j hlt (mem_range.mp hj).le).ne he).elim
    · exact hlt
    exact ((Z.walk_strict hg h j i hlt (mem_range.mp hi).le).ne he.symm).elim
  rw [history,card_image_of_injOn hinj,card_range]

structure Cut where
  extra : Finset (Fin C.size)
  kept : extra ⊆ Z.retained
  cost : k*extra.card ≤ 2*C.size
  hits : ∀ g ∈ Z.retained, ∃ i < k*k, Z.walk g i ∈ Z.stops ∪ extra

theorem cut (hk : 0 < k) : Nonempty Z.Cut := by
  obtain ⟨T,L,hc,hs⟩ := Scope.sparse_cover Z.history hk
  let U := (T ∪ L) ∩ Z.retained
  refine ⟨⟨U,inter_subset_right,?_,?_⟩⟩
  · rw [Fintype.card_fin,← two_mul] at hc
    exact (Nat.mul_le_mul_left k ((card_le_card inter_subset_left).trans
      (card_union_le _ _))).trans hc
  intro g hg
  by_contra! h
  have hL : g ∉ L := fun h' => h 0 (Nat.mul_pos hk hk)
    (mem_union_right _ (mem_inter.mpr ⟨mem_union_right _ h',hg⟩))
  have ht : Disjoint (Z.history g) T := by
    apply disjoint_left.mpr
    intro t ht hT
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact h j (mem_range.mp hj)
      (mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ hT,Z.walk_kept hg j⟩))
  have hw (i) (hi : i < k*k) : Z.walk g i ∉ Z.stops := fun hh => h i hi (mem_union_left _ hh)
  exact (hs g hL ht).ne (Z.history_card hg hw)

end Frame.Masks.Anchor

namespace Frame.Masks.Anchor.Cut

variable {n k P : ℕ} {π : BitString n → Prop} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Frame C A π} {R : D.Masks k} {Z : R.Anchor} (K : Z.Cut)

variable {g h t : Fin C.size}

open Classical

def roots := Z.stops ∪ K.extra

lemma root_subset : K.roots ⊆ Z.retained := union_subset Z.stop_sub K.kept

lemma points_sub : Z.points ⊆ K.roots := fun _ h => mem_union_left _ (mem_union_left _ h)

lemma out_root : D.out ∈ K.roots := K.points_sub Z.output

def distance (g : Fin C.size) :=
  if h : g ∈ Z.retained then Nat.find (K.hits g h) else 0

def endpoint (g : Fin C.size) := Z.walk g (K.distance g)

def line (g : Fin C.size) := (range (K.distance g)).image (Z.walk g)

lemma endpoint_spec (hg : g ∈ Z.retained) :
    K.distance g < k*k ∧ K.endpoint g ∈ K.roots := by
  unfold endpoint
  rw [distance,dite_eq_left hg]
  exact Nat.find_spec (K.hits g hg)

lemma before {d : ℕ} (hg : g ∈ Z.retained) (hd : d < K.distance g) :
    Z.walk g d ∉ K.roots := by
  have hlt := (K.endpoint_spec hg).1
  rw [distance,dite_eq_left hg] at hd hlt
  exact fun h => Nat.find_min (K.hits g hg) hd ⟨hd.trans hlt,h⟩

lemma line_card (g : Fin C.size) : (K.line g).card ≤ k*k := by
  refine card_image_le.trans ?_
  rw [card_range]
  by_cases hg : g ∈ Z.retained
  · exact (K.endpoint_spec hg).1.le
  simp [distance,hg]

lemma line_info (h : t ∈ K.line g) :
    g ∈ Z.retained ∧ t ∈ Z.retained ∧ t ∉ K.roots := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  have hm := mem_range.mp hd
  have hg : g ∈ Z.retained := by
    by_contra hn
    simp [distance,hn] at hm
  exact ⟨hg,Z.walk_kept hg d,K.before hg hm⟩

lemma line_step (ht : t ∈ K.line g) (hs : R.step t h) (hh : h ∈ Z.retained) :
    h ∈ K.line g ∨ h = K.endpoint g := by
  obtain ⟨_,hrt,hn⟩ := K.line_info ht
  have he : h ∈ Z.nexts t := Z.mem_nexts.mpr ⟨hs,hh⟩
  rw [Z.next_eq hrt (fun h => hn (mem_union_left _ h)),mem_singleton] at he
  obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
  rw [he,← walk]
  rcases (Nat.succ_le_of_lt (mem_range.mp hd)).eq_or_lt with he | hlt
  · exact Or.inr (congrArg (Z.walk g) he)
  exact Or.inl (mem_image_of_mem _ (mem_range.mpr hlt))

lemma root_card :
    K.roots.card ≤ Z.points.card + Z.forks.card + K.extra.card :=
  (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

end Frame.Masks.Anchor.Cut

namespace Frame.Masks.Anchor.Cut

variable {n k P : ℕ} {π : BitString n → Prop} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Frame C A π} {R : D.Masks k} {Z : R.Anchor} (K : Z.Cut)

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

end Frame.Masks.Anchor.Cut

end QGCT.Quantum.Residual
