module

public import QGCT.Masking.QueryDenseRows

/-!
# Pairwise bounds on the distinct reference rows

A nontrivial product of two c-fold rows is a parity involving at
most 2c shifts. This gives a uniform off-diagonal bound, including
when one of the two tables is edited.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Dense

open Cycles (row row_sign)
open Oscillation (Good)

variable {n c d : ℕ} {f g u v : BooleanFunction n} {R : ℝ}

def catalogue (g : BooleanFunction n) (c : ℕ) := univ.image (row g c)

theorem catalogued (g : BooleanFunction n) (a : Tuples n c) :
    row g c a ∈ catalogue g c := mem_image_of_mem _ (mem_univ _)

theorem card (g : BooleanFunction n) (c : ℕ) : #(catalogue g c) ≤ (2^n)^c :=
  card_image_le.trans (by simp [BitString])

theorem distinct (hg : Good d g) (hd : 2*c ≤ d)
    (hu : u ∈ catalogue g c) (hv : v ∈ catalogue g c) (h : u ≠ v) :
    |raw u v| ≤ Oscillation.scale n 1 * Oscillation.mass n d := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  obtain ⟨b,_,rfl⟩ := mem_image.mp hv
  obtain ⟨S,hs,he⟩ := Recovery.cancel_pairs (Fin.append a b)
  have hh (x) : sign (row g c a x) * sign (row g c b x) = Oscillation.parity g S x := by
    have ht := he (fun i => sign (translates g i x)) (fun _ => Mixed.sign_sq _)
    rw [Fin.prod_univ_add] at ht
    simp only [Fin.append_left,Fin.append_right,← row_sign] at ht
    exact ht.trans (prod_congr rfl fun i _ => by rw [translates,shift_comm])
  have hp : S.Nonempty := by
    by_contra! ht
    apply h
    funext x
    have hl := hh x
    rw [Oscillation.parity,ht,prod_empty] at hl
    cases hx : row g c a x <;> cases hy : row g c b x <;> first | rfl | norm_num [hx,hy,sign] at hl
  rw [raw,sum_congr rfl (fun x _ => hh x)]
  exact hg.small hp (by omega)

def amplitude (n d : ℕ) (R : ℝ) := Oscillation.scale n 1 * Oscillation.mass n d + 2*(d:ℝ)*R

theorem amplitude_nonneg (n d : ℕ) (hR : 0 ≤ R) : 0 ≤ amplitude n d R := by
  have := Oscillation.scale_pos n 1
  unfold amplitude
  positivity

theorem perturb (hg : Good d g) (hd : 2*c ≤ d) (he : (edits f g:ℝ) ≤ R)
    (hu : u ∈ catalogue g c) (a : Tuples n c) (h : u ≠ row g c a) :
    |bias u (row f c a)| ≤ amplitude n d R / 2^n := by
  rw [bias,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh := distinct hg hd hu (catalogued g a) h
  have hl := (abs_sub_abs_le_abs_sub ..).trans (raw_near u (row f c a) (row g c a))
  have ht : (edits (row f c a) (row g c a):ℝ) ≤ d * R := by
    apply (Nat.cast_le.mpr (row_edits f g a)).trans
    rw [Nat.cast_mul]
    gcongr
    omega
  unfold amplitude
  linarith only [hh,hl,ht]

theorem distinct_bias (hg : Good d g) (hd : 2*c ≤ d) (hR : 0 ≤ R)
    (hu : u ∈ catalogue g c) (hv : v ∈ catalogue g c) (h : u ≠ v) :
    |bias u v| ≤ amplitude n d R / 2^n := by
  rw [bias,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (distinct hg hd hu hv h).trans (le_add_of_nonneg_right (by positivity))

end Coherent.Dense

end QGCT.Masking
