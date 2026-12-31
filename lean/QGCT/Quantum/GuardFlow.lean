module

public import QGCT.Quantum.GuardProfile

/-!
# Classifying all changes through the first changed root

Actual signal changes follow the current formulas once the guards
of all earlier changes are satisfied. Ordinary changes continue
along a target route. A mask changing through another argument
must itself be among the targets.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Chart C A} {R : D.Masks k} {Z : R.Anchor} (K : Z.Cut)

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

lemma follows (hs : T ⊆ D.labels k) (hv : Varies x y T) (hx : K.Ready T x)
    (ha : K.Earlier x y t) (g : Fin C.size) (hl : g ∈ D.live) (hgt : g ≤ t)
    (he : sig C g x ≠ sig C g y) : ∃ i ∈ T, K.route (mark R i) g := by
  have past (u) (hu : u ∈ D.live) (hlt : u < g) (hne : sig C u x ≠ sig C u y) :
      ∃ i ∈ T, u ∈ K.cone (mark R i) := by
    obtain ⟨i,hi,hr⟩ := follows hs hv hx ha u hu (hlt.le.trans hgt) hne
    rcases hr with hr | ⟨hm,hh⟩
    · exact ⟨i,hi,hr⟩
    have hroot : u ∈ K.roots := hh.symm ▸ (K.endpoint_spec hm).2
    exact (hne (ha _ hroot (hlt.trans_le hgt))).elim
  have hp := K.shielded hs hv hx past
  have hv' : Varies x y D.active := fun _ h => hv _ (fun h' => h (D.labels_sub _ (hs h')))
  obtain ⟨w,hw,hh⟩ := D.honest hv' hp he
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
      have hf := D.activate hv' _ hp he
      have hf' := D.fixed_other hv' hf
      rw [← hj] at hf hf' he
      exact (he (R.control j x y hf hf' hs' ((hv _ hjt).symm.trans hs'))).elim
    exact ⟨i,hi,K.step_route hc ⟨hr,hm⟩⟩
termination_by g.val
decreasing_by exact hlt

theorem first (hs : T ⊆ D.labels k) (hv : Varies x y T) (hx : K.Ready T x)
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
  obtain ⟨i,hi,hc⟩ := K.follows hs hv hx hearly t (Z.retained_sub (K.root_subset hr)) le_rfl hne
  rcases hc with hc | ⟨hm,hh⟩
  · exact ((K.cone_info (mark_live R i) hc).2 hr).elim
  have hle : t ≤ g := E.min'_le _ he'
  rw [hh] at hle hne
  exact ⟨i,hi,hm,hle,hne⟩

end QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut
