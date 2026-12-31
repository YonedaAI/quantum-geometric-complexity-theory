module

public import QGCT.Masking.QueryInterpolationProject
public import QGCT.Masking.Witness

/-!
# Counting collisions of systematic projections

Split an address into k leading bits and a remaining word. Add k
parities of the remaining word to the leading bits. The projected
word and remaining word together still determine the address.
Averaging over the parities gives one projection with few collisions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity
open scoped Classical

namespace Coherent.Entropy

open Amplifier

variable {k m : ℕ}

def index (W : Fin k → BitString m) (x : BitString (k+m)) : BitString k :=
  fun i => front k m x i ^^ character (W i) (back k m x)

theorem unique (W : Fin k → BitString m) {x y : BitString (k+m)}
    (h : index W x = index W y) (hh : back k m x = back k m y) : x = y := by
  have hi : front k m x = front k m y := by
    funext i
    have he := congrFun h i
    simp [index,hh] at he
    exact he
  exact (append_front_back x).symm.trans ((congrArg₂ Fin.append hi hh).trans
    (append_front_back y))

theorem average (b c : Bool) {u v : BitString m} (h : u ≠ v) :
    2 * (∑ w : BitString m, if (b ^^ character w u) = (c ^^ character w v)
      then (1:ℕ) else 0) = Fintype.card (BitString m) := by
  have hu (w : BitString m) :
      2 * (if (b ^^ character w u) = (c ^^ character w v) then (1:ℤ) else 0) =
        1 + zs b * zs c * (chi u w * chi v w) := by
    rw [chi_comm u w,chi_comm v w,← character_zs,← character_zs]
    cases b <;> cases c <;> cases character w u <;> cases character w v <;> decide
  have he := sum_congr (s₁ := univ) rfl (fun w _ => hu w)
  rw [← mul_sum,sum_add_distrib,← mul_sum,orthogonality,ite_eq_right h] at he
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,mul_zero,add_zero] at he
  exact_mod_cast he

theorem pair_count {x y : BitString (k+m)} (h : x ≠ y) :
    2^k * (∑ W : Fin k → BitString m, if index W x = index W y then (1:ℕ) else 0) ≤
      Fintype.card (Fin k → BitString m) := by
  by_cases hh : back k m x = back k m y
  · have ht (W : Fin k → BitString m) : index W x ≠ index W y := fun he => h (unique W he hh)
    simp [ht]
  let f (i : Fin k) (w : BitString m) := if (front k m x i ^^ character w (back k m x)) =
      (front k m y i ^^ character w (back k m y)) then (1:ℕ) else 0
  have hu (W : Fin k → BitString m) :
      (if index W x = index W y then (1:ℕ) else 0) = ∏ i, f i (W i) := by
    change _ = ∏ i, if index W x i = index W y i then (1:ℕ) else 0
    rw [prod_ite_zero]
    simp [funext_iff]
  have he := prod_congr (s₁ := univ) rfl (fun i _ =>
    show 2 * (∑ w, f i w) = Fintype.card (BitString m) from average _ _ hh)
  rw [prod_mul_distrib,Fintype.prod_sum] at he
  simp only [prod_const,card_univ,Fintype.card_fin] at he
  simp only [hu,Fintype.card_fun,Fintype.card_fin]
  simpa [BitString] using he.le

def backlog (W : Fin k → BitString m) (S : Finset (BitString (k+m))) :=
  (S.offDiag.filter (fun xy => index W xy.1 = index W xy.2)).image Prod.fst

theorem project (S : Finset (BitString (k+m))) :
    ∃ W : Fin k → BitString m, 2^k * #(backlog W S) ≤ #S*#S := by
  let N := Fintype.card (Fin k → BitString m)
  let E (W : Fin k → BitString m) (xy : BitString (k+m) × BitString (k+m)) :=
    if index W xy.1 = index W xy.2 then (1:ℕ) else 0
  obtain ⟨W,_,hW⟩ := exists_min_image univ
    (fun W : Fin k → BitString m => 2^k * #(backlog W S)) univ_nonempty
  refine ⟨W,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N from Fintype.card_pos)
  calc
    _ = ∑ _ : Fin k → BitString m, 2^k * #(backlog W S) := by simp [N]
    _ ≤ ∑ w : Fin k → BitString m, 2^k * (∑ xy ∈ S.offDiag, E w xy) := by
      apply sum_le_sum
      intro w hw
      apply (hW w hw).trans
      apply Nat.mul_le_mul_left
      apply card_image_le.trans
      rw [card_filter]
    _ = ∑ xy ∈ S.offDiag, 2^k * (∑ w : Fin k → BitString m, E w xy) := by
      rw [← mul_sum,sum_comm,mul_sum]
    _ ≤ ∑ _ ∈ S.offDiag, N := sum_le_sum (fun xy hxy => pair_count (mem_offDiag.mp hxy).2.2)
    _ ≤ N*(#S*#S) := by
      rw [sum_const,smul_eq_mul,mul_comm,offDiag_card]
      exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem halve (S : Finset (BitString (k+m))) (hs : 2 * #S ≤ 2^k) :
    ∃ W : Fin k → BitString m, 2 * #(backlog W S) ≤ #S := by
  obtain ⟨W,hW⟩ := project S
  refine ⟨W,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2^k)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ hW).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hs)

end Coherent.Entropy

end QGCT.Masking
