module

public import QGCT.Quantum.ScopePieces

/-!
# Exact conservation of tree weight

For a union of complete pieces, every internal edge is used
exactly once. Summing bottom-up recurrences therefore leaves
only their root values and external inputs.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k)

variable {T : Finset (Fin C.size)}

def Closed (T : Finset (Fin C.size)) : Prop :=
  ∀ g ∉ Z.roots, degree C (T \ M.read.marked) (.gate g) = if g ∈ T then 1 else 0

lemma retained_closed : Z.Closed Z.retained := by
  intro g hg
  split
  · exact Z.single_slot (by assumption) hg
  · rename_i h
    apply Nat.eq_zero_of_not_pos
    intro hp
    obtain ⟨p,hp,he⟩ := (degree_pos _ _).mp hp
    exact h (Z.retained_earlier hp he)

lemma closed_flow (hT : Z.Closed T) (v : Wire n C.size → ℕ) :
    flow C (T \ M.read.marked) v =
      (∑ i, degree C (T \ M.read.marked) (.input i) * v (.input i)) +
      (∑ g ∈ T \ Z.roots, v (.gate g)) +
       ∑ g ∈ Z.roots, degree C (T \ M.read.marked) (.gate g) * v (.gate g) := by
  rw [flow_sum,add_assoc,← sum_sdiff (subset_univ Z.roots)]
  have hs : T \ Z.roots ⊆ univ \ Z.roots :=
    sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  congr 2
  rw [← sum_subset hs (f:=fun g => degree C (T \ M.read.marked) (.gate g) * v (.gate g))
    (fun g hg hn => by
      have hr := (mem_sdiff.mp hg).2
      have ht : g ∉ T := fun h => hn (mem_sdiff.mpr ⟨h,hr⟩)
      rw [hT g hr,ite_eq_right ht,zero_mul])]
  apply sum_congr rfl
  intro g hg
  rw [hT g (mem_sdiff.mp hg).2,ite_eq_left (mem_sdiff.mp hg).1,one_mul]

lemma closed_work (hT : Z.Closed T) :
    flow C (T \ M.read.marked) Z.work = ∑ g ∈ T \ Z.roots, Z.work (.gate g) := by
  rw [Z.closed_flow hT]
  have hz : (∑ g ∈ Z.roots, degree C (T \ M.read.marked) (.gate g) *
      Z.work (.gate g)) = 0 := by
    exact sum_eq_zero (fun g h => by rw [Z.root_work h,mul_zero])
  have hi (i : Fin n) : Z.work (.input i) = 0 := by rw [work]
  simp [hz,hi]

lemma span_sum (T : Finset (Fin C.size)) :
    (∑ g ∈ T, Z.span g) = (∑ g ∈ T, burden C g) + flow C (T \ M.read.marked) Z.work := by
  unfold span flow
  rw [sum_add_distrib,show T \ M.read.marked = T.filter (· ∉ M.read.marked) by
    ext; simp,sum_filter]
  simp

lemma closed_span (ht : T ⊆ Z.retained) (hT : Z.Closed T) :
    (∑ g ∈ T ∩ Z.roots, Z.span g) = ∑ g ∈ T, burden C g := by
  have h := Z.span_sum T
  rw [← sum_sdiff (show T ∩ Z.roots ⊆ T from inter_subset_left),Z.closed_work hT,
    show T \ (T ∩ Z.roots) = T \ Z.roots by ext; simp] at h
  have he : (∑ g ∈ T \ Z.roots, Z.work (.gate g)) = ∑ g ∈ T \ Z.roots, Z.span g :=
    sum_congr rfl (fun _ hg => Z.inside_work (ht (mem_sdiff.mp hg).1) (mem_sdiff.mp hg).2)
  rw [he] at h
  omega

theorem extra_cost : k*Z.extra.card ≤ 3*C.size := by
  have h := Z.closed_span (Subset.refl _) Z.retained_closed
  rw [inter_eq_right.mpr (show Z.roots ⊆ Z.retained from fun _ hg => Z.root_mem hg)] at h
  calc
    _ = ∑ _ ∈ Z.extra, k := by simp [mul_comm]
    _ ≤ ∑ g ∈ Z.extra, Z.span g := by
      refine sum_le_sum (fun g hg => ?_)
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hg
      exact (mem_filter.mp h₁).2.resolve_left h₂
    _ ≤ ∑ g ∈ Z.roots, Z.span g := sum_le_sum_of_subset sdiff_subset
    _ = ∑ g ∈ Z.retained, burden C g := h
    _ ≤ _ := (sum_le_sum_of_subset (subset_univ _)).trans (total_burden C)

end QGCT.Quantum.Scope.Masking.Anchors
