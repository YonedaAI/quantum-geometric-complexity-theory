module

public import QGCT.Masking.QueryPairsProjection

/-!
# Testing one fixed translation direction suffices on average

One bipartition supplies a uniform derivative on a half cube.
A canonical projector compares this derivative to the half-cube
restrictions of all forbidden derivatives. Every success forces
growth of the original two-cycle matrix.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Langlands.Arithmetic
open Noise (push rest push_rest)
open scoped Classical

namespace Coherent.Pairs

open Witness PlaceGram

variable {n q : ℕ} {F : Finset (BooleanFunction (n+1))} {x : BooleanFunction (n+1)}

def blocked (A : Finset (BooleanFunction n)) (q : ℕ) :=
  univ.filter fun y => ¬ Possible A y q

theorem blocked_mass (A : Finset (BooleanFunction n)) (q : ℕ) :
    #(masks n q) * #(blocked A q) ≤ #A * Fintype.card (BooleanFunction n) := by
  obtain ⟨E,h⟩ := canonical A q
  have he (f) (hf : f ∈ blocked A q) : E.accept f = 0 :=
    (le_of_not_gt (fun hu => (mem_filter.mp hf).2 ((h.universal f).mp hu))).antisymm (E.range f).1
  have hh : (#(blocked A q):ℝ) ≤ ∑ f, (1-E.accept f) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (blocked A q))
      (fun i _ _ => sub_nonneg.mpr (E.range i).2))
    rw [sum_congr rfl (show ∀ f ∈ blocked A q, 1-E.accept f = (1:ℝ)
      from fun f hf => by rw [he f hf,sub_zero])]
    simp
  have hu := (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg #(masks n q))).trans_eq h.loss
  have hv : Module.finrank ℂ (space A q) ≤ #A :=
    (finrank_range_le_card (R := ℂ) (fun f : A => column q f.val)).trans_eq
      (Fintype.card_coe _)
  exact le_trans (by exact_mod_cast hu) (Nat.mul_le_mul_right _ hv)

def side (b : Bool) (f : BooleanFunction (n+1)) : BooleanFunction n := f ∘ push b

def cross (f : BooleanFunction (n+1)) : BooleanFunction n :=
  fun y => side false f y ^^ side true f y

theorem split_inj :
    Function.Injective (fun f : BooleanFunction (n+1) => (cross f, side true f)) := by
  intro f g h
  obtain ⟨hc,ht⟩ := Prod.mk.inj h
  have hs (b : Bool) : side b f = side b g := by
    cases b
    · funext y
      simpa [cross,ht] using congrFun hc y
    exact ht
  funext y
  simpa [side] using congrFun (hs (y 0)) (rest y)

theorem cross_is_pair (f : BooleanFunction (n+1)) :
    cross f = side false (pairTable f (origin _) (push true (origin n))) := by
  funext y
  have he : shift (push true (origin n)) (push false y) = push true y := by
    funext i
    cases i using Fin.cases <;> simp [shift,origin,push]
  simp only [cross,side,Function.comp_apply,pairTable,translates,he,shift_comm (origin _)]
  simp

def projected (F : Finset (BooleanFunction (n+1))) := (family F).image (side false)

theorem cross_gains (h : Possible (projected F) (cross x) q) : Gains F q x := by
  obtain ⟨p,hp,hx,hf⟩ := h.polynomial
  rw [cross_is_pair] at hx
  exact gains_iff.mpr ⟨_,_,polynomial_possible (pull_expansion hp (push false))
    ⟨hx,fun f hh => hf _ (mem_image_of_mem _ hh)⟩⟩

def failures {d : ℕ} (F : Finset (BooleanFunction d)) (q : ℕ) :=
  univ.filter fun y => ¬ Gains F q y

theorem failures_card (F : Finset (BooleanFunction (n+1))) (q : ℕ) :
    #(failures F q) ≤ #(blocked (projected F) q) * Fintype.card (BooleanFunction n) := by
  rw [← card_univ,← card_product]
  apply card_le_card_of_injOn _ _ (Function.Injective.injOn split_inj)
  intro x hx
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun h =>
    (mem_filter.mp hx).2 (cross_gains h)⟩,mem_univ _⟩

theorem failure_mass {d : ℕ} (hd : 0 < d) (F : Finset (BooleanFunction d)) (q : ℕ) :
    #(masks (d-1) q) * #(failures F q) ≤ #F * 2^(2*d) * Fintype.card (BooleanFunction d) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  apply (Nat.mul_le_mul_left _ (failures_card F q)).trans
  rw [Nat.succ_sub_one,← mul_assoc]
  apply (Nat.mul_le_mul_right _ (blocked_mass (projected F) q)).trans
  rw [mul_assoc,show Fintype.card (BooleanFunction n) * Fintype.card (BooleanFunction n) =
    Fintype.card (BooleanFunction (n+1)) by simp [BooleanFunction,BitString,pow_succ,mul_two,pow_add]]
  exact Nat.mul_le_mul_right _ (card_image_le.trans (family_card F))

end Coherent.Pairs

end QGCT.Masking
