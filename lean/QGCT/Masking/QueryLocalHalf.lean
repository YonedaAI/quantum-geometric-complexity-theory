module

public import QGCT.Masking.QueryLocalSize
public import QGCT.Masking.NoiseTag

/-!
# A full half-cube inside the raw local Gram matrix

Restrict the feature masks to one half of the address space.
A table supported there supplies all its original parity features
while a translate supported in the opposite half supplies neutral
signs. This works for every positive number of return cycles.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands.Arithmetic
open scoped Classical ComplexOrder

namespace Coherent.PlaceGram

open Witness Fingerprint Leading
open Noise (push rest rest_push rest_shift push_rest)

variable {n q t s c : ℕ}

def indicators (n t : ℕ) :=
  (masks n t).image Entropy.table

theorem indicators_full (n t : ℕ) :
    (features (indicators n t) t).rank = #(masks n t) := by
  have h : Faces (fun f => f ∈ indicators n t) t := by
    intro S hS
    refine ⟨fun _ => false,fun f hf => ?_⟩
    let T := S.filter (fun x => f x)
    refine mem_image.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,(card_filter_le ..).trans hS⟩,?_⟩
    funext x
    by_cases hx : x ∈ S
    · simp [Entropy.table,T,hx]
    simp [Entropy.table,T,hx,hf x hx]
  rw [← Matrix.rank_self_mul_conjTranspose,← gram_eq]
  apply blocked_full
  rintro x ⟨E,hx,hE⟩
  have hh := E.face_bound h (ε := 0) le_rfl (fun f hf => (hE f (own_cloud hf)).le) x
  exact hx.not_ge (by simpa using hh)

def half (f : BooleanFunction n) : BooleanFunction (n+1) :=
  fun x => if x 0 then false else f (rest x)

theorem push_inj (b : Bool) : Function.Injective (@push n b) := by
  intro x y h
  simpa using congrArg rest h

theorem half_table (S : Finset (BitString n)) :
    half (Entropy.table S) = Entropy.table (S.image (push false)) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [half,Entropy.table,decide_eq_true_eq,mem_image]
  cases hx : x 0 with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]
    refine ⟨fun h => ⟨rest x,h,by rw [← hx,push_rest]⟩,?_⟩
    rintro ⟨a,ha,rfl⟩
    simpa using ha
  | true =>
    simp only [↓reduceIte,Bool.false_eq_true,false_iff]
    rintro ⟨a,ha,he⟩
    simp [← he] at hx

theorem half_small (h : Sparse (n+1) s t) {f : BooleanFunction n} (hf : f ∈ indicators n t) :
    half f ∈ Table.circuits (n+1) s := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hf
  rw [half_table,Table.in_circuits]
  exact h _ (card_image_le.trans (mem_filter.mp hS).2)

theorem half_character (f : BooleanFunction n) (a : BitString n) (S : Finset (BitString n)) :
    character (translates (half f) (push false a)) (S.image (push false)) =
      character (translates f a) S := by
  unfold character QGCT.Langlands.Arithmetic.walsh
  rw [prod_image (push_inj false).injOn]
  apply prod_congr rfl
  intro x _
  simp only [translates,half,rest_shift,rest_push]
  simp [shift]

theorem other_character (f : BooleanFunction n) (a : BitString n) (S : Finset (BitString n)) :
    character (translates (half f) (push true a)) (S.image (push false)) = 1 := by
  unfold character QGCT.Langlands.Arithmetic.walsh
  rw [prod_image (push_inj false).injOn]
  apply prod_eq_one
  intro x _
  simp [translates,half,shift,phaseSign]

end Coherent.PlaceGram

end QGCT.Masking
