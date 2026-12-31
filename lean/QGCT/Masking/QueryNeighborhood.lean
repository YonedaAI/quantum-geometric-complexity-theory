module

public import QGCT.Masking.QueryBlind
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Avoiding all small perturbations of a finite class of tables

A Hamming neighborhood of radius r costs at most (n+1)r extra bits
in the comparison-class counting bound. Any prescribed finite family
of transformations can also be included before taking neighborhoods.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise
open scoped Classical

namespace Coherent

variable {n m b k r d : ℕ} {J I : Type*} [Fintype J] [Fintype I]

def neighborhood (g : BooleanFunction n) (r : ℕ) : Finset (BooleanFunction n) :=
  (range (r+1)).biUnion (sphere g)

theorem neighborhood_mem (g f : BooleanFunction n) (hr : edits f g ≤ r) :
    f ∈ neighborhood g r :=
  mem_biUnion.mpr ⟨edits f g,mem_range.mpr (Nat.lt_succ_of_le hr),
    mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem neighborhood_card (g : BooleanFunction n) (r : ℕ) :
    #(neighborhood g r) ≤ 2^((n+1)*r) := by
  have hu (j : ℕ) (hj : j ∈ range (r+1)) : #(sphere g j) ≤ (2^n)^r := by
    rw [sphere_card]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by positivity)
      (Nat.le_of_lt_succ (mem_range.mp hj)))
  apply (card_biUnion_le.trans (sum_le_sum hu)).trans
  rw [sum_const,card_range,nsmul_eq_mul,pow_mul 2 (n+1),pow_succ,mul_pow,mul_comm _ (2^r)]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)

def buffer (C : Set (BooleanFunction n)) (u : J → BooleanFunction n → BooleanFunction n)
    (r : ℕ) : Finset (BooleanFunction n) :=
  (univ ×ˢ C.toFinset).biUnion (fun p => neighborhood (u p.1 p.2) r)

theorem buffer_card (C : Set (BooleanFunction n)) (u : J → BooleanFunction n → BooleanFunction n)
    (hc : C.ncard ≤ 2^k) (hd : Fintype.card J ≤ 2^d) :
    (↑(buffer C u r) : Set (BooleanFunction n)).ncard ≤ 2^(d+k+(n+1)*r) := by
  rw [Set.ncard_coe_finset]
  apply (card_biUnion_le.trans (sum_le_sum (fun _ _ => neighborhood_card _ _))).trans
  rw [sum_const,card_product,card_univ,nsmul_eq_mul,pow_add,pow_add]
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← Set.toFinset_card] at hc
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hc)

theorem Panel.blind_action (P : Panel n I) (g : BooleanFunction n)
    (C : Set (BooleanFunction n)) (u : J → BooleanFunction n → BooleanFunction n)
    (hc : C.ncard ≤ 2^k) (hd : Fintype.card J ≤ 2^d)
    (hk : d+k+(n+1)*r < b*m) (hb : 2^b*m ≤ 2^n) (hP : 16*m*P.budget < 2^n) :
    ∃ f, edits f g = m ∧ (∀ j h, edits f (u j h) ≤ r → h ∉ C) ∧ ∀ i,
      |(P.test i).accept g - (P.test i).accept f| < P.gap i := by
  obtain ⟨f,hf,hu,hi⟩ := P.blind g _ (buffer_card C u hc hd) hk hb hP
  refine ⟨f,hf,fun j h he hh => hu ?_,hi⟩
  exact mem_biUnion.mpr ⟨(j,h),mem_product.mpr ⟨mem_univ _,Set.mem_toFinset.mpr hh⟩,
    neighborhood_mem _ _ he⟩

end Coherent

end QGCT.Masking
