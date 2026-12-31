module

public import QGCT.Masking.SubsetDegree

/-!
# A nonzero degree-d function is detected on a 2^(-d) fraction of subsets

If the two faces coincide, use induction on either face. Otherwise
their difference is nonzero and has degree at most d-1, and every
nonzero difference contributes at least one nonzero evaluation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions.Binary

variable {X : Type*} [DecidableEq X] {m : ℕ} {x : X} {U : Finset X}

def mass (U : Finset X) (f : Finset X → ℝ) : ℕ :=
  #{V ∈ U.powerset | f V ≠ 0}

theorem mass_insert (hx : x ∉ U) (f : Finset X → ℝ) :
    mass (insert x U) f = mass U f + mass U (fun V => f (insert x V)) := by
  rw [mass,powerset_insert,filter_union,filter_image,card_union_of_disjoint]
  · unfold mass
    congr 1
    apply card_image_of_injOn
    intro V hv W hw he
    have hv' := notMem_of_mem_powerset_of_notMem (mem_filter.mp hv).1 hx
    have hw' := notMem_of_mem_powerset_of_notMem (mem_filter.mp hw).1 hx
    exact (erase_insert hv').symm.trans ((congrArg (·.erase x) he).trans (erase_insert hw'))
  apply disjoint_left.mpr
  intro V hv hw
  obtain ⟨W,_,rfl⟩ := mem_image.mp hw
  exact notMem_of_mem_powerset_of_notMem (mem_filter.mp hv).1 hx (mem_insert_self _ _)

theorem difference_mass (hx : x ∉ U) (f : Finset X → ℝ) :
    mass U (difference x f) ≤ mass (insert x U) f := by
  rw [mass_insert hx]
  unfold mass
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro V hv
  obtain ⟨hu,he⟩ := mem_filter.mp hv
  have hn := notMem_of_mem_powerset_of_notMem hu hx
  rw [difference,erase_eq_of_notMem hn] at he
  by_cases hh : f V = 0
  · exact mem_union_right _ (mem_filter.mpr ⟨hu,by simpa [hh] using he⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨hu,hh⟩)

theorem Degree.distance {f : Finset X → ℝ} (h : Degree m f)
    (hh : ∃ V ⊆ U, f V ≠ 0) : 2^U.card ≤ 2^m * mass U f := by
  induction U using Finset.induction_on generalizing f m with
  | empty =>
    obtain ⟨V,hv,he⟩ := hh
    have hm : 0 < mass ∅ f := card_pos.mpr ⟨V,mem_filter.mpr ⟨mem_powerset.mpr hv,he⟩⟩
    simpa using (show 1 ≤ 2^m * mass ∅ f from Nat.mul_pos (by positivity) hm)
  | @insert x U hx ih =>
    rw [card_insert_of_notMem hx,pow_succ']
    by_cases hg : ∀ V ⊆ U, f (insert x V) = f V
    · have hl : ∃ V ⊆ U, f V ≠ 0 := by
        obtain ⟨V,hv,hv'⟩ := hh
        have hm := mem_powerset.mpr hv
        rw [powerset_insert] at hm
        rcases mem_union.mp hm with he|he
        · exact ⟨V,mem_powerset.mp he,hv'⟩
        obtain ⟨W,hw,rfl⟩ := mem_image.mp he
        rw [hg W (mem_powerset.mp hw)] at hv'
        exact ⟨W,mem_powerset.mp hw,hv'⟩
      have he : mass U (fun V => f (insert x V)) = mass U f := by
        unfold mass
        exact congrArg card (filter_congr fun V hv => by simp only [hg V (mem_powerset.mp hv)])
      rw [mass_insert hx,he,← two_mul,mul_left_comm (2^m)]
      exact Nat.mul_le_mul_left _ (ih h hl)
    push Not at hg
    obtain ⟨V,hv,he⟩ := hg
    cases m with
    | zero => exact (he (h.zero_eq _ _)).elim
    | succ m =>
      have hh' : Binary.difference x f V ≠ 0 := by
        rw [Binary.difference,erase_eq_of_notMem (fun hv' => hx (hv hv'))]
        exact sub_ne_zero.mpr he
      have hi := ih (h.difference x) ⟨V,hv,hh'⟩
      rw [pow_succ' 2 m,mul_assoc]
      exact Nat.mul_le_mul_left _ (hi.trans (Nat.mul_le_mul_left _ (difference_mass hx f)))

end Positions.Binary

end QGCT.Masking
