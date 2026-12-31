module

public import QGCT.Catalog.Growth
public import QGCT.Catalog.Saturation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting all requests below a given complexity, including nonmaximal ones

A maximal affordable pool has at most m+r functions. Once the maximal
pool is specified, one additional bit per member specifies a subpool.
The resulting count has the same leading exponent in the large range.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Sparse

def requests (m r : ℕ) := {S : Pool m | poolCost S ≤ r}

theorem request_count (m r : ℕ) :
    Fintype.card (requests m r) ≤ 2^(width m r + (m+r)) := by
  let F (w : Σ P : Peak m r, Set P.val) : requests m r :=
    ⟨Subtype.val '' w.2,(peaks_exact m r _).mpr ⟨w.1,by
      rintro _ ⟨x,_,rfl⟩
      exact x.property⟩⟩
  have hf : Function.Surjective F := by
    rintro ⟨S,hS⟩
    obtain ⟨P,hP⟩ := (peaks_exact m r S).mp hS
    refine ⟨⟨P,{x : P.val | x.val ∈ S}⟩,Subtype.ext ?_⟩
    ext f
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    intro h
    exact ⟨⟨f,hP h⟩,h,rfl⟩
  apply (Fintype.card_le_of_surjective F hf).trans
  rw [Fintype.card_sigma,Nat.pow_add]
  calc
    _ ≤ ∑ _ : Peak m r, 2^(m+r) := by
      apply Finset.sum_le_sum
      intro P _
      rw [Fintype.card_set,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,P.card]
      exact Nat.pow_le_pow_right (by decide) (min_le_left _ _)
    _ = Fintype.card (Peak m r) * 2^(m+r) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)

theorem rate (hm : m ≤ r) (hr : r ≤ 2^m) : width m r ≤ m*r + 6*r := by
  refine (width_large_upper hm).trans (Nat.add_le_add_right ?_ _)
  apply Nat.clog_le_of_le_pow
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left hr _

def allowance (m r : ℕ) := (m+7)*r + m

theorem small_requests (hm : m ≤ r) (hr : r ≤ 2^m) :
    Fintype.card (requests m r) ≤ 2 ^ allowance m r := by
  refine (request_count _ _).trans (Nat.pow_le_pow_right (by decide) ?_)
  have := rate hm hr
  rw [allowance,Nat.add_mul]
  omega

theorem small_outputs (hm : m ≤ r) (hr : r ≤ 2^m) :
    Fintype.card {f : BooleanFunction m // complexity interpretation (single f) ≤ r} ≤
      2 ^ allowance m r := by
  let F (f : {f : BooleanFunction m // complexity interpretation (single f) ≤ r}) :
      requests m r := ⟨{f.val},(optimalPrice_singleton _).le.trans f.property⟩
  have hf : Function.Injective F := by
    intro f g h
    exact Subtype.ext (Set.singleton_injective (congrArg Subtype.val h))
  exact (Fintype.card_le_of_injective F hf).trans (small_requests hm hr)

end Sparse

end QGCT.Catalog
