module

public import QGCT.Gap.TupleSparseQueries

/-!
# Turning a finite set of tests into one scalar table

Use a binary address and repeat some labels when the number
of tests is not a power of two. Each live section costs at
most the scalar table in every batch, and the two possible
constant sections can be shared across all queries.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Sparse

variable {v : Fin k → BooleanFunction n} {q R t : ℕ}
  {i j : Fin k} {x : BitString n}


open Slices.Lift (Post batch_mono)
open Bundle (fiber mem_fiber anyOf anyOf_post total)
variable {F : Family k q R}

open PairTests.Isolation (Static)
open Slices.Lift (constants constants_cost)

variable {ι : Type} [Fintype ι] {y : ι → BooleanFunction n} {f : BooleanFunction m}

def Sections (y : ι → BooleanFunction n) (f : BooleanFunction m) :=
  ∀ i, ∃ ρ : BitString n → BitString m, Slices.Cut.Simple ρ ∧ f ∘ ρ = y i

theorem Sections.reduce (h : Sections y f) :
    Bound (Set.range y) {f} (Fintype.card ι) 2 := by
  let I := {i : ι // ¬ Static (y i)}
  let z : I → BooleanFunction n := fun i => y i.val
  have hi : Set.range y ⊆ Set.range z ∪ constants n := by
    rintro _ ⟨i,rfl⟩
    by_cases hs : Static (y i)
    · obtain ⟨b,hb⟩ := hs
      exact Or.inr ⟨b,hb.symm⟩
    exact Or.inl ⟨⟨i,hs⟩,rfl⟩
  intro N
  have hu (i : I) : batchCost {z i} N ≤ batchCost {f} N := by
    obtain ⟨ρ,hs,he⟩ := h i.val
    have hl : Slices.Cut.Live ρ f := fun ⟨b,hb⟩ => i.property ⟨b,he.symm.trans hb⟩
    have hh := Slices.Cut.singleton_batch hs hl N
    rw [he] at hh
    exact (Nat.le_add_right _ _).trans hh
  apply ((batch_mono hi N).trans (Voting.batch_union _ _ _)).trans
  apply Nat.add_le_add _ ((batchCost_upper _ _).trans (Nat.mul_le_mul_left _ (constants_cost _)))
  apply ((Voting.batch_range _ _).trans (sum_le_sum (fun i _ => hu i))).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)

def width (w : ℕ) := Nat.log 2 w + 1

theorem width_upper (h : 0 < k) : 2^width k ≤ 2*k := by
  rw [width,pow_succ,Nat.mul_comm 2 k]
  exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 h.ne')

theorem width_lower (k : ℕ) : k ≤ 2^width k :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le

structure Address (y : ι → BooleanFunction n) (f : BooleanFunction m) : Prop where
  pieces : Sections y f
  upper : Bound {f} (Set.range y) 1 (6*Fintype.card ι)

theorem address [Nonempty ι] (y : ι → BooleanFunction n) :
    ∃ f : BooleanFunction (n+width (Fintype.card ι)), Address y f := by
  let d := width (Fintype.card ι)
  have ht : Fintype.card ι ≤ Fintype.card (BitString d) := by
    rw [rows]
    exact width_lower _
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le ht
  obtain ⟨b,hb⟩ := a.injective.hasLeftInverse
  let V : Table n d := y ∘ b
  refine ⟨flatten V,?_,?_⟩
  · intro i
    refine ⟨fun x => Fin.append x (a i),?_,?_⟩
    · intro j hj
      cases j using Fin.addCases with
      | left j => exact ⟨j,fun x => Fin.append_left _ _ _⟩
      | right j => exact (hj ⟨a i j,funext fun x => Fin.append_right _ _ _⟩).elim
    funext x
    rw [Function.comp_apply,flatten_apply]
    exact congrArg (fun j => y j x) (hb i)
  intro N
  have hs : Set.range V ⊆ Set.range y := Set.range_comp_subset_range _ _
  have hh : 3*2^d ≤ 6*Fintype.card ι := by
    have hu : 2^d ≤ 2*Fintype.card ι := width_upper Fintype.card_pos
    omega
  rw [one_mul]
  exact ((presents V).uniform.2.1 N).trans
    (Nat.add_le_add (batch_mono hs N) (Nat.mul_le_mul_left _ hh))

end Sparse

end QGCT.Gap.Tuple