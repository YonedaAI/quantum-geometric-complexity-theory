module

public import QGCT.Consistency.Honesty

/-!
# Both signs of the inner product on a restricted set of columns

On any four or more retained columns, at least a quarter of the
points carry each truth value. Every rectangle of one sign has
at most one full column's worth of points.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Catalog.Split.Parity

namespace Panel

variable {u v : BitString d}

open Coins

variable {Y : Finset (BitString d)} {h a T S : ℕ} {Q : Type}
  {P : MultiTapePTM k Bool Q}

open Trail

variable {N : MultiTapeNTM k Bool Q} {e : Bool}

abbrev Side (Y : Finset (BitString d)) (e : Bool) :=
  {z : Point d // z ∈ cells Y ∧ Parity.target z = e}

theorem cells_rect (Y : Finset (BitString d)) : Witness.Rect (cells Y) :=
  fun _ _ y hy => mem_cells.mpr ((mem_cells (z := y)).mp hy)

theorem quarter (e : Bool) (hy : 4 ≤ Y.card) :
    (cells Y).card ≤ 4*Fintype.card (Side Y e) := by
  have hb := bias (g := fun _ => !e) (v := !e) (cells_rect Y) (fun _ _ => rfl)
  have he := estimate (a := 1) (j := 0) hy (Subset.refl (cells Y))
    (by simpa only [pow_zero,one_mul] using hb :
      (∑ z ∈ cells Y, score (fun _ => !e) z)^2 ≤
        (2:ℝ)^0 * (((cells Y).card:ℝ)*2^d))
  have hx (z : Point d) : score (fun _ => !e) z =
      1-2*(if Parity.target z = e then 1 else 0 : ℝ) := by
    rw [score_eq]
    cases e <;> cases Parity.target z <;> norm_num
  simp only [hx,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,
    sum_boole,volume,pow_one] at he
  have hc : (cells Y).card ≤ 4*#{z ∈ cells Y | Parity.target z = e} := by
    exact_mod_cast (show ((cells Y).card : ℝ) ≤
      4*#{z ∈ cells Y | Parity.target z = e} by linarith)
  rw [Fintype.card_subtype]
  simpa only [← filter_filter,filter_mem_eq_inter,univ_inter] using hc

theorem side_count (e : Bool) (hh : 2 ≤ h) (hy : 2^h ≤ Y.card) :
    2^(d+h-2) ≤ Fintype.card (Side Y e) := by
  have hu := quarter e ((Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans hy)
  rw [cells_card] at hu
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [show 4 = 2^2 by decide,← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ d+h),pow_add]
  exact (Nat.mul_le_mul_left _ hy).trans hu

theorem monochrome {A : Finset (Point d)} (hA : Witness.Rect A)
    (hed : ∀ z ∈ A, Parity.target z = e) : A.card ≤ 2^d := by
  have hb := bias (g := fun _ => e) (v := e) hA (fun _ _ => rfl)
  have he (z) (hz : z ∈ A) : score (fun _ => e) z = 1 := by rw [score_eq,hed _ hz]; simp
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one,pow_two] at hb
  by_cases hc : A.card = 0
  · rw [hc]; exact Nat.zero_le _
  have hp : (0:ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero hc
  exact_mod_cast le_of_mul_le_mul_left hb hp

theorem side_small {F : Finset (Side Y e)}
    (hm : ∀ x ∈ F, ∀ y ∈ F, Parity.target (x.val.1,y.val.2) = e) : F.card ≤ 2^d := by
  let A := F.image (fun x => x.val.1)
  let B := F.image (fun x => x.val.2)
  have hr : Witness.Rect (A ×ˢ B) :=
    fun _ hx _ hy => mem_product.mpr ⟨(mem_product.mp hx).1,(mem_product.mp hy).2⟩
  have ht : ∀ z ∈ A ×ˢ B, Parity.target z = e := by
    rintro ⟨a,b⟩ hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    obtain ⟨x,hx,he⟩ := mem_image.mp ha
    obtain ⟨y,hy,hf⟩ := mem_image.mp hb
    change x.val.1 = a at he
    change y.val.2 = b at hf
    subst a b
    exact hm x hx y hy
  refine le_trans ?_ (monochrome hr ht)
  exact card_le_card_of_injOn Subtype.val
    (fun _ hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩)
    Subtype.val_injective.injOn


end Panel

end QGCT.Consistency
