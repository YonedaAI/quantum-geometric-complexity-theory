module

public import QGCT.Quantum.ResidualFlow

/-!
# Retention and promised readout at the sparse cut
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame.Masks.Anchor.Cut

variable {n k P : ℕ} {π : BitString n → Prop} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Frame C A π} {R : D.Masks k} {Z : R.Anchor} (K : Z.Cut)

variable {g h t : Fin C.size}

open Classical

variable {f : BooleanFunction n} {i : Fin n}

include K in
theorem all_kept (hb : D.Bound P) (hc : C.Computes interpretation (single f))
    (hf : Robust π f A (amount k P)) : R.marked ⊆ Z.retained := by
  intro g hg
  obtain ⟨i,_,rfl⟩ := mem_image.mp hg
  have hs : {i.val} ⊆ D.labels k := singleton_subset_iff.mpr i.property
  have hh : (K.assignment i.val \ {i.val}).card ≤ amount k P := by
    refine (card_le_card sdiff_subset).trans ((K.assignment_card hb i.property).trans ?_)
    unfold amount
    omega
  obtain ⟨x,y,px,py,hx,hxy,he⟩ := hf _ (D.sub (D.labels_sub k i.property)) (K.assignment i.val \ {i.val}) (by simp) hh (background R)
  have hx' : K.Ready {i.val} x := by simpa [Ready,Fixed] using hx
  have hv : Varies x y {i.val} := fun _ h => hxy _ (by simpa using h)
  obtain ⟨j,hj,hm,_⟩ := K.first px py hs hv hx' K.out_root (D.out_change hc he)
  rw [mem_singleton.mp hj,mark_eq] at hm
  exact hm

lemma label_owner (hm : R.marked ⊆ Z.retained) (hi : i ∈ D.labels k) : K.owner i ∈ K.roots := by
  rw [owner,mark,dite_eq_left hi]
  exact (K.endpoint_spec (hm (R.marker_mem _))).2

def observe (g : Fin C.size) (x : BitString n) := if g ∈ K.roots then sig C g x else false

theorem readout (hm : R.marked ⊆ Z.retained) (hc : C.Computes interpretation (single f)) :
    Reading π f (D.labels k) K.owner K.assignment (background R) K.observe := by
  constructor
  · intro i hi g hg x y px py hv hx
    by_cases hr : g ∈ K.roots
    · rw [observe,observe,ite_eq_left hr,ite_eq_left hr]
      by_contra h
      have hp : K.Ready {i} x := by simpa [Ready] using hx
      obtain ⟨j,hj,_,hle,_⟩ := K.first px py (singleton_subset_iff.mpr hi) hv hp hr h
      rw [mem_singleton.mp hj] at hle
      exact hg.not_ge hle
    simp [observe,hr]
  intro i hi j hj _ he x y px py hv hx ho
  by_contra h
  have hp : K.Ready {i,j} x := by simpa [Ready] using hx
  have hs := insert_subset hi (singleton_subset_iff.mpr hj)
  obtain ⟨l,hl,_,_,hne⟩ := K.first px py hs hv hp K.out_root (D.out_change hc h)
  rw [observe,observe,ite_eq_left (K.label_owner hm hi),ite_eq_left (K.label_owner hm hi)] at ho
  rcases mem_insert.mp hl with rfl | h'
  · exact hne ho
  rw [mem_singleton.mp h',← he] at hne
  exact hne ho

def ancestors (D : Frame C A π) : ℕ → Finset (Fin C.size) → Finset (Fin C.size)
  | 0, T => T
  | d+1, T => ancestors D d (T ∪ T.biUnion D.parents)

lemma ancestors_card (D : Frame C A π) (d : ℕ) (T : Finset (Fin C.size)) :
    (ancestors D d T).card ≤ 3^d*T.card := by
  induction d generalizing T with
  | zero => simp [ancestors]
  | succ d ih =>
    have h : (T ∪ T.biUnion D.parents).card ≤ 3*T.card := by
      have := Scope.Masking.Anchors.union_cost (S:=T) (v:=D.parents) (fun t _ => D.parents_card t)
      have := card_union_le T (T.biUnion D.parents)
      omega
    rw [ancestors,pow_succ,mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ h)

lemma walk_mem (Z : R.Anchor) {d j : ℕ} {T : Finset (Fin C.size)}
    (hj : j ≤ d) (ht : Z.walk g j ∈ T) : g ∈ ancestors D d T := by
  induction d generalizing T j with
  | zero =>
    have h : j = 0 := by omega
    simpa [h,walk,ancestors] using ht
  | succ d ih =>
    rw [ancestors]
    cases j with
    | zero => exact ih (j:=0) (Nat.zero_le _) (mem_union_left _ ht)
    | succ j =>
      apply ih (Nat.le_of_succ_le_succ hj)
      rw [walk] at ht
      by_cases h : Z.walk g j ∈ Z.retained ∧ Z.walk g j ∉ Z.stops
      · have hs := (Z.step_advance h.1 h.2).1
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨_,ht,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs.1).2⟩⟩)
      rw [advance,dite_eq_right h] at ht
      exact mem_union_left _ ht

lemma ties_card (hm : R.marked ⊆ Z.retained) (i : Fin n) :
    (ties (D.labels k) K.owner i).card ≤ 3^(k*k) := by
  let T := ties (D.labels k) K.owner i
  have hinj : Set.InjOn (mark R) ↑T := by
    intro j hj l hl he
    rw [mark,dite_eq_left (mem_filter.mp hj).1,mark,dite_eq_left (mem_filter.mp hl).1] at he
    exact congrArg Subtype.val (R.unique he)
  have hsub : T.image (mark R) ⊆ ancestors D (k*k) {K.owner i} := by
    apply image_subset_iff.mpr
    intro j hj
    obtain ⟨h,he⟩ := mem_filter.mp hj
    have ht : mark R j ∈ Z.retained := by rw [mark,dite_eq_left h];exact hm (R.marker_mem _)
    exact walk_mem Z (K.endpoint_spec ht).1.le (mem_singleton.mpr he)
  rw [← card_image_of_injOn hinj]
  exact (card_le_card hsub).trans (by simpa using ancestors_card D (k*k) {K.owner i})

end Frame.Masks.Anchor.Cut

namespace Frame.Masks.Anchor.Cut

variable {n k P : ℕ} {π : BitString n → Prop} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Frame C A π} {R : D.Masks k} {Z : R.Anchor} (K : Z.Cut)

variable {g h t : Fin C.size}

open Classical

variable {η : ℕ}

theorem label_cost (hm : R.marked ⊆ Z.retained)
    (hl : (D.labels k).card ≤ ((D.labels k).image K.owner).card + η) :
    3*k*(D.labels k).card ≤ k*D.live.card + 2*k*(D.heavy k).card + 6*C.size + 2*k + k*η := by
  have h₁ : ((D.labels k).image K.owner).card ≤ K.roots.card :=
    card_le_card (image_subset_iff.mpr fun _ hi => K.label_owner hm hi)
  have h₂ : 3*(D.labels k).card ≤ D.live.card + 2*Z.points.card + K.extra.card + η := by
    have := K.root_card
    have := Z.volume hm
    omega
  linarith only [Nat.mul_le_mul_left k h₂,Z.cost,K.cost]

end Frame.Masks.Anchor.Cut

end QGCT.Quantum.Residual
