module

public import QGCT.Cycles.ProfileSize
public import QGCT.Langlands.ArithmeticWalsh

/-!
# A sharp order bound for every restriction of a table comparison

On N rows the first differing joint count, whenever one exists, can
be taken to use at most d marks for any d with N < 2^d.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Profiles

open Marking
variable {I K : Type*}

open QGCT.Langlands.Arithmetic

def tables (f g : I → α → Bool) : Tables α I where
  left i x := f x i
  right i x := g x i

variable [Fintype I] {f g : I → α → Bool} {T : Finset α} {d : ℕ}

theorem moment_of_balanced (h : Balanced (tables f g) S) (ht : (T:Set α) ⊆ S) :
    walshMoment f univ T=walshMoment g univ T := by
  obtain ⟨π,hπ⟩ := h
  exact Fintype.sum_equiv π _ _ fun x =>
    prod_congr rfl fun a ha => congrArg phaseSign (hπ x a (ht ha))

theorem count_of_balanced (h : Balanced (tables f g) S) (ht : (T:Set α) ⊆ S) :
    jointCount f univ T=jointCount g univ T :=
  pattern_eq_of_walsh f g univ univ T
    (fun U hu => moment_of_balanced h (Set.Subset.trans (by exact hu) ht))
    (fun _ => true)

theorem balanced_iff_counts (hd : Fintype.card I < 2^d) (f g : I → α → Bool) (S : Set α) :
    Balanced (tables f g) S ↔
      ∀ T : Finset α, (T:Set α) ⊆ S → T.card ≤ d → jointCount f univ T=jointCount g univ T := by
  constructor
  · exact fun h _ ht _ => count_of_balanced h ht
  intro h
  let r (u : I → α → Bool) := fun x (i : S) => u x i.val
  have he (u : I → α → Bool) (T : Finset S) :
      jointCount (r u) univ T=jointCount u univ (T.image Subtype.val) := by
    unfold jointCount
    congr 1
    ext x
    simp only [r,mem_filter,Finset.forall_mem_image]
  obtain ⟨π,hπ⟩ := exists_equiv_of_jointCount_eq (r f) (r g) d hd (fun T ht => by
    rw [he,he]
    refine h _ ?_ (card_image_le.trans ht)
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property)
  exact ⟨π,fun x i hi => congrFun (hπ x) ⟨i,hi⟩⟩

theorem balanced_iff_moments (hd : Fintype.card I < 2^d) (f g : I → α → Bool) (S : Set α) :
    Balanced (tables f g) S ↔
      ∀ T : Finset α, (T:Set α) ⊆ S → T.card ≤ d → walshMoment f univ T=walshMoment g univ T := by
  constructor
  · exact fun h _ ht _ => moment_of_balanced h ht
  intro h
  rw [balanced_iff_counts hd]
  intro T ht hc
  exact pattern_eq_of_walsh f g univ univ T
    (fun U hu => h U (Set.Subset.trans (by exact hu) ht) ((card_le_card hu).trans hc))
    (fun _ => true)

theorem minimal_bound (f g : I → α → Bool) (ht : differs (tables f g) T)
    (hm : ∀ U : Finset α, U ⊂ T → ¬differs (tables f g) U) :
    2^(T.card-1) ≤ Fintype.card I := by
  by_contra! hc
  apply ht
  rw [balanced_iff_counts hc]
  intro U hu hd
  have he : U ⊂ T := ⟨hu,by
    intro hh
    have hT : T.Nonempty := ne_empty_iff_nonempty.mp (by
      rintro rfl
      exact ht ⟨1,by simp⟩)
    have hp := card_pos.mpr hT
    have h' := card_le_card hh
    omega⟩
  exact count_of_balanced (not_not.mp (hm U he)) Set.Subset.rfl

end Profiles

end Switching

end QGCT.Cycles
