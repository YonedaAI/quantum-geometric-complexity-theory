module

public import QGCT.Masking.QueryWitnessOrbit
public import QGCT.Masking.DistinctDegree

/-!
# The Gram matrix of a class of orbits uses only low marked moments

Take the single feature matrix for all members of the class and
all of their translations. Its Gram matrix is assembled by summing
the marked moment of each symmetric difference. The full address
labels never occur together in any entry when 2t is small.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Langlands.Arithmetic
open scoped Matrix ComplexOrder Classical

namespace Coherent.Witness

open Fingerprint

variable {n t : ℕ} {x : BooleanFunction n} {F : Finset (BooleanFunction n)}

def mismatch (S T : masks n t) : Recovery.Tests n (2*t) :=
  ⟨(S.val \ T.val) ∪ (T.val \ S.val),by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_le_card sdiff_subset).trans (mem_filter.mp S.property).2)
      ((card_le_card sdiff_subset).trans (mem_filter.mp T.property).2))⟩

theorem character_split (f : BooleanFunction n) (S T : Finset (BitString n)) :
    character f S = character f (S \ T) * character f (S ∩ T) := by
  unfold character QGCT.Langlands.Arithmetic.walsh
  rw [← prod_union (Disjoint.mono_right inter_subset_right sdiff_disjoint),sdiff_union_inter]

theorem multiply (f : BooleanFunction n) (S T : masks n t) :
    character f S.val * character f T.val = character f (mismatch S T).val := by
  rw [character_split f S.val T.val,character_split f T.val S.val,inter_comm T.val,
    mul_mul_mul_comm,← sq,show character f (S.val ∩ T.val)^2 = 1 from walsh_sq _ _,mul_one]
  unfold character QGCT.Langlands.Arithmetic.walsh
  exact (prod_union (Disjoint.mono_right sdiff_subset sdiff_disjoint)).symm

def features (F : Finset (BooleanFunction n)) (t : ℕ) :
    Matrix (masks n t) (F × BitString n) ℂ :=
  Matrix.of fun S fa => column t (translates fa.1.val fa.2) S

theorem span_features (F : Finset (BooleanFunction n)) (t : ℕ) :
    Submodule.span ℂ (Set.range (features F t).col) = space (cloud F) t := by
  unfold space
  apply congrArg (Submodule.span ℂ)
  ext y
  constructor
  · rintro ⟨⟨f,a⟩,rfl⟩
    exact ⟨⟨translates f.val a,mem_cloud.mpr ⟨f.val,f.property,a,rfl⟩⟩,rfl⟩
  rintro ⟨⟨g,hg⟩,rfl⟩
  obtain ⟨f,hf,a,rfl⟩ := mem_cloud.mp hg
  exact ⟨⟨⟨f,hf⟩,a⟩,rfl⟩

abbrev Data (n t : ℕ) := BooleanFunction n → Recovery.Tests n (2*t) → ℝ

def gram (D : Data n t) (F : Finset (BooleanFunction n)) :
    Matrix (masks n t) (masks n t) ℂ :=
  Matrix.of fun S T => ∑ f ∈ F, (D f (mismatch S T):ℂ)

theorem gram_eq (F : Finset (BooleanFunction n)) (t : ℕ) :
    gram (t := t) (Recovery.distinct n (2*t)) F = features F t * (features F t)ᴴ := by
  ext S T
  rw [gram,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,← sum_coe_sort F]
  apply sum_congr rfl
  intro f _
  have he : (Recovery.distinct n (2*t) f.val (mismatch S T):ℂ) =
      walshMoment (translates f.val) univ (mismatch S T).val :=
    (translates_walsh f.val _).symm
  rw [he,walshMoment]
  apply sum_congr rfl
  intro a _
  rw [Matrix.conjTranspose_apply,← starRingEnd_apply]
  exact (multiply (translates f.val a) S T).symm.trans
    (congrArg (character (translates f.val a) S.val * ·)
      (real_character (translates f.val a) T.val).symm)

theorem gram_rank (F : Finset (BooleanFunction n)) (t : ℕ) :
    (gram (t := t) (Recovery.distinct n (2*t)) F).rank = Module.finrank ℂ (space (cloud F) t) := by
  rw [gram_eq,Matrix.rank_self_mul_conjTranspose,← Matrix.finrank_span_range_col,span_features]

theorem gram_criterion :
    Possible (cloud F) x t ↔ (gram (t := t) (Recovery.distinct n (2*t)) F).rank <
      (gram (t := t) (Recovery.distinct n (2*t)) (insert x F)).rank := by
  rw [possible_iff_dimension,gram_rank,gram_rank]

end Coherent.Witness

end QGCT.Masking
