module

public import QGCT.Quantum.ResidualCuts

/-!
# Tracing a first changed cut value on the promise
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

def watched (R : D.Masks k) (t : Fin C.size) :=
  (univ.filter fun j : ↥(D.labels k) => R.marker j ∈ D.readers (.gate t)).image Subtype.val

lemma watches (R : D.Masks k) {j : ↥(D.labels k)} (h : R.marker j ∈ D.readers (.gate t)) :
    j.val ∈ watched R t := mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

lemma watched_card (R : D.Masks k) (t : Fin C.size) :
    (watched R t).card ≤ (D.readers (.gate t)).card := by
  apply card_image_le.trans
  rw [← card_image_of_injective _ R.unique]
  exact card_le_card (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2)

def mark (R : D.Masks k) (i : Fin n) :=
  if h : i ∈ D.labels k then R.marker ⟨i,h⟩ else D.out

def owner (i : Fin n) := K.endpoint (mark R i)

def background (R : D.Masks k) (i : Fin n) :=
  if h : i ∈ D.labels k then R.bit ⟨i,h⟩ else D.z i

def assignment (i : Fin n) :=
  D.shield (.input i) ∪ (K.cone (mark R i)).biUnion
    (fun g => D.shield (.gate g) ∪ watched R g)

def footprint (k P : ℕ) := k*P + span k*(k*P+k)

def amount (k P : ℕ) := footprint k P + 3*(k*P)+1

variable {i : Fin n}

lemma mark_live (R : D.Masks k) (i : Fin n) : mark R i ∈ D.live := by
  rw [mark]
  split
  · exact R.marker_live _
  exact D.keep

lemma mark_eq (R : D.Masks k) (i : ↥(D.labels k)) : mark R i.val = R.marker i := by
  rw [mark,dite_eq_left i.property]

lemma controls (R : D.Masks k) (i : ↥(D.labels k)) : background R i.val = R.bit i := by
  rw [background,dite_eq_left i.property]

lemma agrees (R : D.Masks k) (w : Wire n C.size) :
    Fixed (background R) D.z (D.shield w) := by
  intro i hi
  have hn : i ∉ D.labels k := fun h => disjoint_left.mp (D.shield_free) hi (D.labels_sub k h)
  rw [background,dite_eq_right hn]

lemma assignment_card (hb : D.Bound P) (hi : i ∈ D.labels k) :
    (K.assignment i).card ≤ footprint k P := by
  refine (card_union_le _ _).trans (Nat.add_le_add
    ((D.shield_card hb _).trans (Nat.mul_le_mul_right _ (D.label_expense hi))) ?_)
  refine (Scope.Masking.Anchors.union_cost ?_).trans
    (Nat.mul_le_mul_right _ (K.cone_card (mark_live R i)))
  intro g hg
  have h := K.cone_light (mark_live R i) hg
  unfold weight at h
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((D.shield_card hb _).trans (Nat.mul_le_mul_right _ (by omega)))
    ((watched_card R _).trans (by omega)))

def Ready (T : Finset (Fin n)) (x : BitString n) :=
  Fixed x (background R) (T.biUnion K.assignment \ T)

lemma ready_guard {T : Finset (Fin n)} {x : BitString n} (hs : T ⊆ D.labels k)
    (hx : K.Ready T x) (hi : i ∈ T) {w : Wire n C.size}
    (hw : D.shield w ⊆ K.assignment i) : Fixed x D.z (D.shield w) := by
  intro j hj
  have hn : j ∉ T := fun h => disjoint_left.mp (D.shield_free) hj (D.labels_sub _ (hs h))
  exact (hx _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,hw hj⟩,hn⟩)).trans
    (agrees R w j hj)

lemma ready_mask {T : Finset (Fin n)} {x : BitString n} (hx : K.Ready T x) (hi : i ∈ T)
    (ht : t ∈ K.cone (mark R i)) {j : ↥(D.labels k)}
    (he : R.marker j ∈ D.readers (.gate t)) (hn : j.val ∉ T) :
    x j.val = R.bit j := by
  have hm : j.val ∈ K.assignment i := mem_union_right _
    (mem_biUnion.mpr ⟨_,ht,mem_union_right _ (watches R he)⟩)
  exact (hx _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,hm⟩,hn⟩)).trans (controls R j)

end Frame.Masks.Anchor.Cut

namespace Frame.Masks.Anchor.Cut

variable {n k P : ℕ} {π : BitString n → Prop} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Frame C A π} {R : D.Masks k} {Z : R.Anchor} (K : Z.Cut)

variable {g h t : Fin C.size}

open Classical

variable {x y : BitString n} {T : Finset (Fin n)}

def Earlier (x y : BitString n) (t : Fin C.size) :=
  ∀ u ∈ K.roots, u < t → sig C u x = sig C u y

lemma shielded (hs : T ⊆ D.labels k) (hv : Varies x y T) (hx : K.Ready T x)
    (past : ∀ u ∈ D.live, u < g → sig C u x ≠ sig C u y →
      ∃ i ∈ T, u ∈ K.cone (mark R i)) : D.Shielded x y g := by
  constructor
  · intro i hi
    have h : i ∈ T := by_contra fun hn => hi (hv i hn)
    exact K.ready_guard hs hx h subset_union_left
  intro u hu hlt he
  obtain ⟨i,hi,hc⟩ := past u hu hlt he
  exact K.ready_guard hs hx hi
    (fun _ hj => mem_union_right _ (mem_biUnion.mpr ⟨u,hc,mem_union_left _ hj⟩))

lemma follows (px : π x) (py : π y) (hs : T ⊆ D.labels k) (hv : Varies x y T) (hx : K.Ready T x)
    (ha : K.Earlier x y t) (g : Fin C.size) (hl : g ∈ D.live) (hgt : g ≤ t)
    (he : sig C g x ≠ sig C g y) : ∃ i ∈ T, K.route (mark R i) g := by
  have past (u) (hu : u ∈ D.live) (hlt : u < g) (hne : sig C u x ≠ sig C u y) :
      ∃ i ∈ T, u ∈ K.cone (mark R i) := by
    obtain ⟨i,hi,hr⟩ := follows px py hs hv hx ha u hu (hlt.le.trans hgt) hne
    rcases hr with hr | ⟨hm,hh⟩
    · exact ⟨i,hi,hr⟩
    have hroot : u ∈ K.roots := hh.symm ▸ (K.endpoint_spec hm).2
    exact (hne (ha _ hroot (hlt.trans_le hgt))).elim
  have hp := K.shielded hs hv hx past
  have hv' : Varies x y D.active := fun _ h => hv _ (fun h' => h (D.labels_sub _ (hs h')))
  obtain ⟨w,hw,hh⟩ := D.honest px py hv' hl hp he
  cases w with
  | input i =>
    have hi : i ∈ T := by_contra (fun hn => hh (hv i hn))
    have heq : g = mark R i := by
      rw [mark,dite_eq_left (hs hi)]
      exact R.sole _ _ (mem_filter.mpr ⟨hl,hw⟩)
    exact ⟨i,hi,heq.symm ▸ K.start g⟩
  | gate u =>
    have h := D.prior _ _ hw
    obtain ⟨i,hi,hc⟩ := past u h.1 h.2 hh
    have hr : g ∈ D.readers (.gate u) := mem_filter.mpr ⟨hl,hw⟩
    by_cases hm : g ∈ R.marked
    · obtain ⟨j,_,hj⟩ := mem_image.mp hm
      by_cases hjt : j.val ∈ T
      · refine ⟨j.val,hjt,?_⟩
        rw [mark_eq,hj]
        exact K.start _
      have hs' := K.ready_mask hx hi hc (j:=j) (hj.symm ▸ hr) hjt
      have hf := D.activate px py hv' _ hp he
      have hf' := D.fixed_other hv' hf
      rw [← hj] at hf hf' he
      exact (he (R.control j x y px py hf hf' hs' ((hv _ hjt).symm.trans hs'))).elim
    exact ⟨i,hi,K.step_route hc ⟨hr,hm⟩⟩
termination_by g.val
decreasing_by exact hlt

theorem first (px : π x) (py : π y) (hs : T ⊆ D.labels k) (hv : Varies x y T) (hx : K.Ready T x)
    (hg : g ∈ K.roots) (he : sig C g x ≠ sig C g y) :
    ∃ i ∈ T, mark R i ∈ Z.retained ∧ K.owner i ≤ g ∧ sig C (K.owner i) x ≠ sig C (K.owner i) y := by
  let E := K.roots.filter fun u => sig C u x ≠ sig C u y
  have he' : g ∈ E := mem_filter.mpr ⟨hg,he⟩
  let t := E.min' ⟨g,he'⟩
  have ht : t ∈ E := E.min'_mem _
  have hearly : K.Earlier x y t := by
    intro u hu hl
    by_contra h
    exact (E.min'_le u (mem_filter.mpr ⟨hu,h⟩)).not_gt hl
  obtain ⟨hr,hne⟩ := mem_filter.mp ht
  obtain ⟨i,hi,hc⟩ := K.follows px py hs hv hx hearly t (Z.retained_sub (K.root_subset hr)) le_rfl hne
  rcases hc with hc | ⟨hm,hh⟩
  · exact ((K.cone_info (mark_live R i) hc).2 hr).elim
  have hle : t ≤ g := E.min'_le _ he'
  rw [hh] at hle hne
  exact ⟨i,hi,hm,hle,hne⟩

end Frame.Masks.Anchor.Cut

end QGCT.Quantum.Residual
