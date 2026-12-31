module

public import QGCT.Quantum.ScopeTrace

/-!
# The earliest changed root contains a target leaf

The statement holds for any number of targets, as long as the input
agrees with the prescribed context for each target away from the other
targets. Singleton and two-element target sets suffice below.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k)

variable {x y z : BitString n} {T H : Finset (Fin n)} {i : Fin n} {t g : Fin C.size}
    {f : BooleanFunction n}

lemma same_boundary (ha : Z.Earlier x y t) (g : Fin C.size) :
    Z.values t x (.gate g) = Z.values t y (.gate g) := by
  by_cases h : g ∈ Z.roots ∧ g < t
  · rw [values,values,ite_eq_left h,ite_eq_left h,ha g h.1 h.2]
  rw [values,values,ite_eq_right h,ite_eq_right h]

lemma changed_target (hm : M.read.marked ⊆ Z.retained) (hx : Z.Prepared T z x)
    (hxy : Varies x y T) (ha : Z.Earlier x y t)
    (he : Z.values t x (.input i) ≠ Z.values t y (.input i)) : i ∈ T := by
  by_cases hi : i ∈ M.S
  · let j : ↥M.S := ⟨i,hi⟩
    by_cases h : M.read.marker j ≤ t
    · have hne : signal C (M.read.marker j) x ≠ signal C (M.read.marker j) y := by
        simpa [values,j,hi,show M.read.marker ⟨i,hi⟩ ≤ t from h] using he
      exact (Z.front hm hx hxy ha _ h hne).mask j rfl
    simp [values,hi,show ¬M.read.marker ⟨i,hi⟩ ≤ t from h] at he
  by_contra hn
  exact he (by simp [values,hi,hxy _ hn])

lemma first_hits (hm : M.read.marked ⊆ Z.retained)
    (hs : T ⊆ M.S ∪ H) (hx : Z.Prepared T z x) (hxy : Varies x y T)
    (ha : Z.Earlier x y t) (ht : t ∈ Z.roots) (hne : signal C t x ≠ signal C t y) :
    ∃ i ∈ T, t ∈ owners Z.roots (residue Z.tree M.S H z) i := by
  obtain ⟨j,hj,hsel⟩ := (Z.front hm hx hxy ha t le_rfl hne).kept (Z.root_mem ht)
  rw [Z.owner_root ht] at hsel
  rw [← Z.residue_value hs hx hj hsel,← Z.residue_value hs (Z.prepared_other hx hxy) hj hsel] at hne
  obtain ⟨w,hw,hv⟩ := Term.change _ hne
  cases w with
  | gate g => exact (hv (Z.same_boundary ha g)).elim
  | input i =>
    rw [Term.hit_pos] at hw
    exact ⟨i,Z.changed_target hm hx hxy ha hv,mem_filter.mpr ⟨ht,hw⟩⟩

theorem changed (hm : M.read.marked ⊆ Z.retained)
    (hs : T ⊆ M.S ∪ H) (hx : Z.Prepared T z x) (hxy : Varies x y T)
    (hg : g ∈ Z.roots) (hne : signal C g x ≠ signal C g y) :
    ∃ t ≤ g, signal C t x ≠ signal C t y ∧
      ∃ i ∈ T, t ∈ owners Z.roots (residue Z.tree M.S H z) i := by
  let D := Z.roots.filter fun t => signal C t x ≠ signal C t y
  have hd : g ∈ D := mem_filter.mpr ⟨hg,hne⟩
  let t := D.min' ⟨g,hd⟩
  have ht : t ∈ D := D.min'_mem _
  obtain ⟨hr,he⟩ := mem_filter.mp ht
  have ha : Z.Earlier x y t := by
    intro u hu hlt
    by_contra h
    exact (D.min'_le u (mem_filter.mpr ⟨hu,h⟩)).not_gt hlt
  exact ⟨t,D.min'_le _ hd,he,Z.first_hits hm hs hx hxy ha hr he⟩

lemma out_changed (M : Masking C A) (hc : C.Computes interpretation (single f))
    (h : f x ≠ f y) : signal C M.out x ≠ signal C M.out y := by
  unfold signal
  rw [← M.output]
  change C.eval interpretation x 0 ≠ C.eval interpretation y 0
  rw [hc,hc,single_apply,single_apply]
  exact h

end QGCT.Quantum.Scope.Masking.Anchors
