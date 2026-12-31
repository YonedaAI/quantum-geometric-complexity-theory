module

public import QGCT.Masking.TensorDegree

/-!
# Distinct translated labels have the same degree threshold

Repeated occurrences of an input cancel in pairs. Each tensor entry
through a fixed order is therefore a set-indexed measurement on at
most that many labels. Every such set-indexed measurement is itself
one of the available tensor entries.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Recovery

variable {n ℓ d t : ℕ}

def labels (S : Finset (BitString n)) (i : Fin S.card) := (S.equivFin.symm i).val

theorem labels_prod (S : Finset (BitString n)) (F : BitString n → ℝ) :
    ∏ i, F (labels S i) = ∏ x ∈ S, F x := by
  rw [← prod_coe_sort S F]
  exact Fintype.prod_equiv S.equivFin.symm _ _ fun _ => rfl

theorem cancel_pairs (xs : Fin ℓ → BitString n) :
    ∃ S : Finset (BitString n), S.card ≤ ℓ ∧
      ∀ F : BitString n → ℝ, (∀ x, F x ^ 2 = 1) → ∏ i, F (xs i) = ∏ x ∈ S, F x := by
  induction ℓ with
  | zero => exact ⟨∅,by simp,fun _ _ => by simp⟩
  | succ ℓ ih =>
    obtain ⟨S,hs,he⟩ := ih (Fin.tail xs)
    by_cases hx : xs 0 ∈ S
    · refine ⟨S.erase (xs 0),by rw [card_erase_of_mem hx]; omega,?_⟩
      intro F hF
      rw [Fin.prod_univ_succ]
      change F (xs 0) * (∏ i, F (Fin.tail xs i)) = _
      rw [he _ hF,← mul_prod_erase _ _ hx,← mul_assoc,← sq,hF,one_mul]
    refine ⟨insert (xs 0) S,by rw [card_insert_of_notMem hx]; omega,?_⟩
    intro F hF
    rw [Fin.prod_univ_succ,prod_insert hx]
    exact congrArg (F (xs 0) * ·) (he _ hF)

abbrev Tests (n ℓ : ℕ) := {S : Finset (BitString n) // S.card ≤ ℓ}

def distinct (n ℓ : ℕ) (f : BooleanFunction n) (S : Tests n ℓ) : ℝ :=
  moment f (labels S.val)

theorem through_distinct (i : Entries n ℓ) :
    ∃ S : Tests n ℓ, ∀ f : BooleanFunction n, through n ℓ f i = distinct n ℓ f S := by
  obtain ⟨S,hs,he⟩ := cancel_pairs i.2
  refine ⟨⟨S,hs.trans (Nat.le_of_lt_succ i.1.isLt)⟩,fun f => ?_⟩
  apply sum_congr rfl
  intro a _
  let F (x : BitString n) := sign (f (shift a x))
  have hf (x : BitString n) : F x ^ 2 = 1 := by
    unfold F
    cases f (shift a x) <;> norm_num [sign]
  exact (he F hf).trans (labels_prod S F).symm

theorem through_coord (i : Entries n ℓ) :
    Readout (distinct n ℓ) t 1 (fun f => through n ℓ f i) := by
  obtain ⟨S,he⟩ := through_distinct i
  exact (Readout.coord S).congr fun f _ => (he f).symm

theorem distinct_coord (S : Tests n ℓ) :
    Readout (through n ℓ) t 1 (fun f => distinct n ℓ f S) :=
  Readout.coord (M := through n ℓ) ⟨⟨S.val.card,Nat.lt_succ_of_le S.property⟩,labels S.val⟩

theorem distinct_exact_iff (ho : Odd t) (ht : t ≤ 2^n) :
    Exact (distinct n ℓ) t d ↔ min t (2^n-t) / 2 ≤ ℓ/2*d :=
  ⟨fun h => through_lower (h.strictSign.change distinct_coord) ht,
    fun hd => ((through_exact_iff ho ht).mpr hd).change through_coord⟩

theorem distinct_sign_iff (ho : Odd t) (ht : t ≤ 2^n) :
    StrictSign (distinct n ℓ) t d ↔ min t (2^n-t) / 2 ≤ ℓ/2*d :=
  ⟨fun h => through_lower (h.change distinct_coord) ht,
    fun hd => ((distinct_exact_iff ho ht).mpr hd).strictSign⟩

end Recovery

end QGCT.Masking
