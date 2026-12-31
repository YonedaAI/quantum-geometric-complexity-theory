module

public import QGCT.Masking.QueryPairsTop

/-!
# The rank of derivative features at low orders

A sparse indicator family already spans every feature whenever
q < n. For any positive even cycle count, every derivative
column is an actual tuple column in the local trace Gram matrix.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Pairs

open Witness Fingerprint PlaceGram

variable {n q c : ℕ} {F : Finset (BooleanFunction n)}

def derivatives (F : Finset (BooleanFunction n)) (q : ℕ) :
    Matrix (masks n q) (F × BitString n) ℂ :=
  Matrix.of fun U fa => character (difference fa.1.val fa.2) U.val

def extend (u : masks n q → ℂ) (S : Finset (BitString n)) :=
  if h : S ∈ masks n q then u ⟨S,h⟩ else 0

theorem extend_mem (u : masks n q → ℂ) (S : masks n q) : extend u S.val = u S :=
  dite_eq_left S.property

theorem extend_degree (u : masks n q → ℂ) : Degree (extend u) q := by
  intro S hs
  exact dite_eq_right (fun h : S ∈ masks n q => hs.not_ge (mem_filter.mp h).2)

theorem extend_vanish (u : masks n q → ℂ)
    (h : ∑ S, u S • (derivatives F q).row S = 0) :
    Vanishes (extend u) F := by
  intro f hf a
  have hh := congrFun h (⟨f,hf⟩,a)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
  rw [← sum_subset (subset_univ (masks n q)) (by
    intro S _ hS
    rw [extend,dite_eq_right hS,zero_mul]),← sum_coe_sort (masks n q)]
  simp_rw [extend_mem]
  exact hh

theorem independent (hn : q < n) (hc : Covers F q) :
    LinearIndependent ℂ (derivatives F q).row := by
  rw [Fintype.linearIndependent_iff]
  intro u hu S
  rw [← extend_mem u S]
  exact annihilator hn hc (extend_degree u) (extend_vanish u hu) _

theorem derivative_rank (hn : q < n) (hc : Covers F q) :
    (derivatives F q).rank = #(masks n q) :=
  (independent hn hc).rank_matrix.trans (Fintype.card_coe _)

theorem difference_trace (f : BooleanFunction n) (a : BitString n) (S : Finset (BitString n)) :
    character (difference f a) S =
      character (translates f a) S * character (translates f (origin n)) S := by
  simp only [character,QGCT.Langlands.Arithmetic.walsh,difference,phaseSign_xor,
    prod_mul_distrib,translates,shift_origin,mul_comm]

theorem derivative_columns (hc : 0 < c) (he : Even c) (F : Finset (BooleanFunction n)) (q : ℕ) :
    (derivatives F q).rank ≤ (columns translates c q F).rank := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have hj : Odd j := by obtain ⟨u,hu⟩ := he; exact ⟨u-1,by omega⟩
  let i : F × BitString n → F × (Fin (j+1) → BitString n) :=
    fun fa => (fa.1,Fin.cons fa.2 (fun _ => origin n))
  have hh : derivatives F q = (columns translates (j+1) q F).submatrix id i := by
    ext S fa
    simp only [derivatives,Matrix.of_apply,Matrix.submatrix_apply,columns,id_eq,i,
      Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,prod_const,card_univ,Fintype.card_fin]
    obtain ⟨k,hk⟩ := hj
    rw [difference_trace,hk,pow_succ,pow_mul,show character _ _ ^ 2 = 1 from walsh_sq _ _,
      one_pow,one_mul]
  rw [hh]
  exact Matrix.rank_submatrix_le _ _ _
    (ne_top_of_le_ne_top ENat.card_lt_top_of_finite.ne (Matrix.eRank_le_card_width _))

end Coherent.Pairs

end QGCT.Masking
