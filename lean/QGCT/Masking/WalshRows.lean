module

public import QGCT.Masking.WalshCondition
public import QGCT.Masking.PositionCover

/-!
# Sampling a translating family of Walsh rows

On a given set of frequencies, every translate of an independent
collection of rows remains independent. Double counting the translates
of a basis bounds the probability of increasing the rank in one draw.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Module Submodule Rigidity

namespace Positions

variable {n : ℕ} {I : Type} [Fintype I] {S : Pool n}

def row (S : Pool n) (x : BitString n) (w : S) : ℝ := chi w.val x

def rowSpace (S : Pool n) := span ℝ (Set.range (row S))

def rowRank (S : Pool n) := finrank ℝ (rowSpace S)

theorem rank_le (S : Pool n) : rowRank S ≤ S.card := by
  simpa [rowRank,finrank_pi] using (rowSpace S).finrank_le

theorem independent_shift {b : I → BitString n} (hb : LinearIndependent ℝ (row S ∘ b))
    (a : BitString n) : LinearIndependent ℝ (fun i => row S (shift a (b i))) := by
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro c h
  apply hb c
  funext w
  have he := congrFun h w
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row,chi_shift,Int.cast_mul,Pi.zero_apply] at he
  simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,row,Pi.zero_apply]
  have hh : (chi w.val a : ℝ) ≠ 0 := by
    have hs : (chi w.val a : ℝ)^2 = 1 := by exact_mod_cast chi_sq w.val a
    intro hz
    simp [hz] at hs
  apply mul_left_cancel₀ hh
  rw [mul_sum,mul_zero,← he]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def outside (U : Submodule ℝ (S → ℝ)) (x : BitString n) : ℕ := by
  classical
  exact if row S x ∈ U then 0 else 1

theorem outside_bound (U : Submodule ℝ (S → ℝ)) {b : I → BitString n}
    (hb : LinearIndependent ℝ (row S ∘ b)) :
    Fintype.card I ≤ finrank ℝ U + ∑ i, outside U (b i) := by
  classical
  let T := univ.filter fun i => row S (b i) ∈ U
  have hs : span ℝ (Set.range ((row S ∘ b) ∘ fun i : T => i.val)) ≤ U := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (mem_filter.mp i.property).2
  have ht := finrank_mono hs
  rw [finrank_span_eq_card (hb.comp _ Subtype.val_injective),Fintype.card_coe] at ht
  have he : T.card + ∑ i, outside U (b i) = Fintype.card I := by
    rw [show T.card = ∑ i, if row S (b i) ∈ U then 1 else 0 by simp [T],← sum_add_distrib]
    calc
      _ = ∑ _ : I, 1 := sum_congr rfl fun i _ => by
        by_cases h : row S (b i) ∈ U <;> simp [outside,h]
      _ = _ := by simp
  exact he.ge.trans (Nat.add_le_add_right ht _)

theorem outside_total (U : Submodule ℝ (S → ℝ)) :
    Fintype.card (BitString n) * (rowRank S - finrank ℝ U) ≤
      rowRank S * ∑ x, outside U x := by
  obtain ⟨I,b,hi,hb,he⟩ := exists_linearIndependent' ℝ (row S)
  let _ : Fintype I := Fintype.ofInjective b hi
  have hd : rowRank S = Fintype.card I := by
    rw [rowRank,rowSpace,← hb,finrank_span_eq_card he]
  have ht (a : BitString n) : rowRank S - finrank ℝ U ≤
      ∑ i, outside U (shift a (b i)) := by
    rw [hd]
    exact Nat.sub_le_iff_le_add.mpr ((outside_bound U (b := fun i => shift a (b i))
      (independent_shift he a)).trans (Nat.add_comm _ _).le)
  have hh := sum_le_sum (s := univ) (fun a _ => ht a)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hh
  apply hh.trans
  have hz (i : I) : ∑ a, outside U (shift a (b i)) = ∑ x, outside U x :=
    Fintype.sum_equiv (translate (b i)) _ _ fun a => congrArg _ (shift_comm _ _)
  simp [hz,hd]

end Positions

end QGCT.Masking
