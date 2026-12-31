module

public import QGCT.Masking.QueryPairsOmission

/-!
# Extracting the top switch equation from an annihilating polynomial

Weight the equations on all independently painted pairs by the
top sign product. Only masks containing one point from every pair
survive. At the maximal degree there is exactly one such point per pair.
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

variable {n k : ℕ} {a : BitString n} {x : Tuple n k}
    {A : Finset (BitString n) → ℂ} {F : Finset (BooleanFunction n)}

def Covers (F : Finset (BooleanFunction n)) (k : ℕ) :=
  ∀ S : Finset (BitString n), #S ≤ k → Entropy.table S ∈ F

def Degree (A : Finset (BitString n) → ℂ) (k : ℕ) :=
  ∀ S, k < #S → A S = 0

def Vanishes (A : Finset (BitString n) → ℂ) (F : Finset (BooleanFunction n)) :=
  ∀ f ∈ F, ∀ a, ∑ S, A S * character (difference f a) S = 0

theorem Covers.painted (hc : Covers F k) (x : Tuple n k) (b : BitString k) :
    paint x b ∈ F :=
  hc _ (card_image_le.trans ((card_filter_le ..).trans_eq (by simp)))

theorem top_equation (hc : Covers F k) (hd : Degree A k) (hv : Vanishes A F)
    (hx : Separated a x) : ∑ e, A (choices a x e) = 0 := by
  let B := fun S b => weight b * character (difference (paint x b) a) S
  have hz : ∑ S, A S * ∑ b, B S b = 0 := by
    simp only [mul_sum,B]
    rw [sum_comm]
    apply sum_eq_zero
    intro b _
    have hh := hv _ (hc.painted x b) a
    calc
      _ = weight b * ∑ S, A S * character (difference (paint x b) a) S := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm ..
      _ = _ := by rw [hh,mul_zero]
  have hzero (S : Finset (BitString n)) (_ : S ∈ univ)
      (hs : S ∉ univ.image (choices a x)) : A S * ∑ b, B S b = 0 := by
    rcases lt_or_ge k #S with h|h
    · rw [hd S h,zero_mul]
    exact mul_eq_zero_of_right _ (missing_pair hx h hs)
  rw [← sum_subset (subset_univ _) hzero,sum_image hx.choose_inj.injOn] at hz
  have he (e : BitString k) : ∑ b, B (choices a x e) b = Fintype.card (BitString k) := by
    simp only [B,hx.trace,← sq,weight_sq]
    simp
  simp_rw [he] at hz
  rw [← sum_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_right (by positivity)

def top (A : Finset (BitString n) → ℂ) (x : Tuple n k) :=
  if Function.Injective x then A (univ.image x) else 0

theorem top_zero (hn : k < n) (hc : Covers F k) (hd : Degree A k)
    (hv : Vanishes A F) (x : Tuple n k) : top A x = 0 := by
  by_cases hx : Function.Injective x
  swap
  · exact ite_eq_right hx
  apply exact_zero (A := fun y => top A y) hn _ hx
  intro a y hy
  have he (e) : top A (move a e y) = A (choices a y e) := ite_eq_left (hy.unique e)
  simp_rw [he]
  exact top_equation hc hd hv hy

theorem degree_zero (hn : k < n) (hc : Covers F k) (hd : Degree A k)
    (hv : Vanishes A F) {S : Finset (BitString n)} (hs : #S = k) : A S = 0 := by
  subst k
  let x : Tuple n (#S) := fun i => (S.equivFin.symm i).val
  have hi : Function.Injective x := Subtype.val_injective.comp S.equivFin.symm.injective
  have he : univ.image x = S := by
    ext y
    exact ⟨fun hy => by obtain ⟨i,_,rfl⟩ := mem_image.mp hy; exact (S.equivFin.symm i).property,
      fun hy => mem_image.mpr ⟨S.equivFin ⟨y,hy⟩,mem_univ _,by simp [x]⟩⟩
  simpa only [top,ite_eq_left hi,he] using top_zero hn hc hd hv x

theorem annihilator (hn : k < n) (hc : Covers F k) (hd : Degree A k) (hv : Vanishes A F) :
    ∀ S, A S = 0 := by
  induction k with
  | zero =>
    intro S
    rcases Nat.eq_zero_or_pos #S with hh|hh
    · exact degree_zero hn hc hd hv hh
    exact hd S hh
  | succ k ih =>
    apply ih (lt_trans (Nat.lt_succ_self k) hn) (fun S hS => hc S (hS.trans (Nat.le_succ _)))
    intro S hS
    rcases eq_or_lt_of_le (show k+1 ≤ #S from hS) with he|he
    · exact degree_zero hn hc hd hv he.symm
    exact hd S he

end Coherent.Pairs

end QGCT.Masking
