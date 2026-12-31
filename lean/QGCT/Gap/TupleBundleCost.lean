module

public import QGCT.Gap.TupleBundlePin

/-!
# Folding the label terms

A nonempty disjunction of p signals of cost c uses at most
(c+1)p−1 gates. The fibers of a surjection partition the
labels, giving a total decoder budget of 2k−d.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Bundle

open PairTests.Isolation (Static nonstatic_values)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin d → BooleanFunction n} {π : Fin k → Fin d}
  {i j : Fin k} {l : Fin d}


variable {ρ : Fin d → Fin k} {X : BitString (n+k+(k+1))}

open Slices.Lift (Post)

def anyOf (a : Fin k → BooleanFunction n) (I : Finset (Fin k)) : BooleanFunction n :=
  fun x => decide (∃ i ∈ I, a i x = true)

theorem anyOf_post {a : Fin k → BooleanFunction n} {c : ℕ}
    (ha : ∀ i, Post S (a i) c) (I : Finset (Fin k)) (hI : I.Nonempty) :
    Post S (anyOf a I) ((c+1)*I.card-1) := by
  induction I using Finset.induction_on with
  | empty => exact (not_nonempty_empty hI).elim
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi]
    rcases eq_empty_or_nonempty I with rfl|h
    · have he : anyOf a (insert i ∅) = a i := by funext x; simp [anyOf]
      rw [he]
      simpa using ha i
    have he : anyOf a (insert i I) = fun x => a i x || anyOf a I x := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [anyOf]
    have hu := Nat.mul_pos (Nat.succ_pos c) (card_pos.mpr h)
    have hstep (r : ℕ) (hr : 0 < r) : r+(c+1)-1 = c+(r-1)+1 := by omega
    rw [he,Nat.mul_add,Nat.mul_one,hstep _ hu]
    exact (ha i).or (ih h)

theorem bucket_post (n : ℕ) (I : Finset (Fin k)) (h : I.Nonempty) :
    Post (inputs _) (bucket n I) (2*I.card-1) := by
  apply anyOf_post (c:=1) (a:=tag n) _ I h
  intro i
  have hl : Post (inputs _) (label n i) 0 := Post.wire ⟨_,rfl⟩
  have he : Post (inputs _) (enable n i) 0 := Post.wire ⟨_,rfl⟩
  exact hl.and he

theorem fiber_nonempty (hπ : Function.Surjective π) (l : Fin d) : (fiber π l).Nonempty := by
  obtain ⟨i,hi⟩ := hπ l
  exact ⟨i,mem_fiber.mpr hi⟩

theorem bucket_cost (n : ℕ) (hπ : Function.Surjective π) (l : Fin d) :
    complexity interpretation (single (bucket n (fiber π l))) + 1 ≤ 2*(fiber π l).card := by
  have h := fiber_nonempty hπ l
  have he := post_batch (bucket_post n _ h) 1
  rw [batch_inputs Set.Subset.rfl,batchCost_one,Lift.cost_single,zero_add,one_mul] at he
  have := card_pos.mpr h
  omega

theorem total (π : Fin k → Fin d) : (∑ l, (fiber π l).card) = k := by
  simpa [fiber] using sum_card_fiberwise_eq_card_filter univ univ π

def buckets (n : ℕ) (π : Fin k → Fin d) := Set.range fun l => bucket n (fiber π l)

theorem buckets_cost (n : ℕ) (hπ : Function.Surjective π) :
    poolCost (buckets n π) ≤ 2*k-d := by
  have he := sum_le_sum (s:=univ) (fun l _ => bucket_cost n hπ l)
  rw [sum_add_distrib,← mul_sum,total,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one] at he
  apply (Voting.range_cost _).trans
  simp only [Nat.cast_id] at he
  omega

theorem project_cost (n : ℕ) (hπ : Function.Surjective π) :
    poolCost (Voting.coordinates (read n π)) ≤ 2*k-d := by
  have hi : Voting.coordinates (read n π) ⊆ inputs _ ∪ buckets n π := by
    rintro _ ⟨i,rfl⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨(i.castAdd k).castAdd (k+1),by funext x; simp [read,pin,trim]⟩
    | right i =>
      cases i using Fin.cases with
      | zero => exact Or.inl ⟨Fin.natAdd (n+k) 0,by funext x; simp [read,pin,codes]⟩
      | succ i => exact Or.inr ⟨i,by funext x; simp [read,pin,codes]⟩
  have h := batch_relative hi 1
  rw [batchCost_one,batchCost_one] at h
  exact h.trans (buckets_cost _ hπ)

end Bundle

end QGCT.Gap.Tuple