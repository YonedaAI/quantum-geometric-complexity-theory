module

public import QGCT.Masking.QueryPairsChoice

/-!
# An unrepresented pair annihilates a Fourier coefficient

Flip the label on an untouched pair. The evaluated parity stays
fixed while the top character of the label cube changes sign.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Pairs

open Witness Fingerprint Leading

variable {n k : ℕ} {a : BitString n} {x : Tuple n k} {S : Finset (BitString n)}

def flip (i : Fin k) (b : BitString k) : BitString k :=
  fun j => if j = i then !(b j) else b j

theorem flip_inv (i : Fin k) : Function.Involutive (flip i) := by
  intro b
  funext j
  by_cases h : j = i <;> simp [flip,h]

theorem flip_weight (i : Fin k) (b : BitString k) : weight (flip i b) = -weight b := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => phaseSign (b j)) (mem_univ i)]
  have hh : phaseSign (flip i b i) = -phaseSign (b i) := by
    cases hb : b i <;> norm_num [flip,hb,phaseSign]
  rw [hh,neg_mul]
  exact congrArg (fun z => -(phaseSign (b i) * z))
    (prod_congr rfl fun j hj => by simp [flip,(mem_erase.mp hj).1])

theorem flip_paint {i : Fin k} {y : BitString n} (h : x i ≠ y) (b : BitString k) :
    paint x (flip i b) y = paint x b y := by
  apply Bool.eq_iff_iff.mpr
  rw [painted,painted]
  constructor <;> rintro ⟨j,hj,he⟩ <;>
    have hn : j ≠ i := fun he' => h (he' ▸ he)
  · exact ⟨j,by simpa [flip,hn] using hj,he⟩
  exact ⟨j,by simpa [flip,hn] using hj,he⟩

theorem omit_pair {i : Fin k} (hm : ∀ v, pair a x (i,v) ∉ S) (b : BitString k) :
    character (difference (paint x (flip i b)) a) S = character (difference (paint x b) a) S := by
  apply prod_congr rfl
  intro y hy
  have h₁ : x i ≠ y := fun he => hm false (by change x i ∈ S; rwa [he])
  have h₂ : x i ≠ shift a y := fun he => hm true (by
    change shift a (x i) ∈ S
    rwa [he,shift_twice])
  rw [difference,difference,flip_paint h₁,flip_paint h₂]

theorem missing_pair (h : Separated a x) (hs : #S ≤ k)
    (hn : S ∉ univ.image (choices a x)) :
    ∑ b, weight b * character (difference (paint x b) a) S = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, ∀ v, pair a x (i,v) ∉ S := by
    by_contra! hh
    exact hn (h.cover hs hh)
  have he : ∑ b, weight b * character (difference (paint x b) a) S =
      -∑ b, weight b * character (difference (paint x b) a) S := by
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv ((flip_inv i).toPerm _)
    intro b
    change _ = -(weight (flip i b) * character (difference (paint x (flip i b)) a) S)
    rw [flip_weight,omit_pair hi,neg_mul,neg_neg]
  linear_combination (norm := ring) he / 2

end Coherent.Pairs

end QGCT.Masking
