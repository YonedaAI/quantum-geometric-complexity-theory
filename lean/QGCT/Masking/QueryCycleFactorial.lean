module

public import QGCT.Masking.QueryMixedPlaces
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Many representatives of the same row

Repeat a list of distinct shifts after an arbitrary permutation.
The first list and the permutation are recoverable from the full
tuple. Besides a power of the space size this contributes a
factorial to the useful signal at even cycle counts.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Cycles

variable {n r l m k : ℕ}

abbrev Pairings (n l : ℕ) := (Fin l ↪ BitString n) × Equiv.Perm (Fin l)

def paired (a : Fin r → BitString n) (p : Pairings n l) : Fin (r+(l+l)) → BitString n :=
  Fin.append a (Fin.append p.1 (p.1 ∘ p.2))

theorem paired_injective (a : Fin r → BitString n) :
    Function.Injective (paired (l := l) a) := by
  rintro ⟨e,σ⟩ ⟨d,τ⟩ h
  have he : e = d := by
    ext i : 1
    have hh := congrFun h (Fin.natAdd r (Fin.castAdd l i))
    simpa only [paired,Fin.append_right,Fin.append_left] using hh
  subst d
  have hh : σ = τ := by
    ext i : 1
    apply e.injective
    simpa only [paired,Fin.append_right,Function.comp_apply] using
      congrFun h (Fin.natAdd r (Fin.natAdd l i))
  rw [hh]

theorem paired_row (a : Fin r → BitString n) (p : Pairings n l) (f : BooleanFunction n) :
    row f (r+(l+l)) (paired a p) = row f r a := by
  funext x
  have hh : ∏ i, sign (translates f (p.1 (p.2 i)) x) = ∏ i, sign (translates f (p.1 i) x) :=
    Equiv.prod_comp p.2 (fun i => sign (translates f (p.1 i) x))
  have ht : (∏ i, sign (translates f (p.1 i) x))^2 = 1 := by
    rw [← prod_pow]
    simp only [Mixed.sign_sq,prod_const_one]
  apply show Function.Injective sign from by
    intro b c
    cases b <;> cases c <;> norm_num [sign]
  rw [row_sign,row_sign,Fin.prod_univ_add]
  simp only [paired,Fin.append_left,Fin.append_right]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,Function.comp_apply,hh,← sq,ht,mul_one]

theorem energy_factorial (a : Fin r → BitString n) (f : BooleanFunction n)
    (z : Fin m → BitString n) (l : ℕ) :
    ((((2^n:ℕ).descFactorial l:ℕ):ℝ) * l.factorial) * (m:ℝ)^(2*k) ≤
      energy (r+(l+l)) k (row f r a) z f := by
  let F (j : Fin (r+(l+l)) → BitString n) :=
    (correlation (row f r a) z (row f (r+(l+l)) j) (origin n))^(2*k)
  let S := univ.image (paired (l := l) a)
  have he : ∑ j ∈ S, F j ≤ ∑ j, F j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (even_two_mul k).pow_nonneg _)
  apply le_trans _ he
  rw [show S = univ.image (paired (l := l) a) from rfl,sum_image (paired_injective a).injOn]
  have hh (p : Pairings n l) : F (paired a p) = (m:ℝ)^(2*k) := by
    unfold F origin
    rw [paired_row,at_origin]
  simp only [hh,sum_const,card_univ,Pairings,Fintype.card_prod,Fintype.card_embedding_eq,
    Fintype.card_perm,rows,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,le_refl]

end Coherent.Cycles

end QGCT.Masking
