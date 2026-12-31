module

public import QGCT.Cycles.Losses
public import QGCT.Cycles.CertificateChecks

/-!
# Optimal clause count and an ordinary gate bound from maximal rejections
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Quantified

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Closure Marking
variable {n h g : ℕ}

open Certificate

variable {M : Set α → Prop} {I J K : Type*}

/-- Each clause fails on an interval. Its negative literals have indices
in A, and its positive literals have indices outside B. This permits
mixed signs, tautological clauses, and the empty clause. -/
def Clauses (M : Set α → Prop) (A B : I → Set α) :=
  ∀ S, M S ↔ ∀ i, ¬ (A i ⊆ S ∧ S ⊆ B i)

theorem clauses_of_monotone [Finite α] (hm : Monotone M) :
    Clauses M (fun _ : Losses M => ∅) Subtype.val := by
  intro S
  simpa using losses_iff hm S

theorem Clauses.lower [Fintype α] [Fintype I] {A B : I → Set α} (h : Clauses M A B) :
    Fintype.card (Losses M) ≤ Fintype.card I := by
  have hc (T : Losses M) : ∃ i, T.val=B i := by
    have ht := mt (h T.val).mpr T.property.1
    push Not at ht
    obtain ⟨i,hi,hj⟩ := ht
    have hb : ¬ M (B i) := fun hm => (h _).mp hm i ⟨hi.trans hj,Set.Subset.rfl⟩
    exact ⟨i,Set.Subset.antisymm hj (T.property.2 hb hj)⟩
  choose f hf using hc
  exact Fintype.card_le_of_injective f (fun s t he => Subtype.ext
    ((hf s).trans ((congrArg B he).trans (hf t).symm)))

theorem positive_clause (T : Set (Fin n)) : Budget (fun z => ¬ visible z ⊆ T) (n+1) := by
  let E := univ.filter fun i => i∉T
  have hp (i : Fin n) :
      Synthesis interpretation (inputs n) {fun z : BitString n => z i} 0 :=
    Synthesis.of_mem ⟨i,rfl⟩
  have h := Synthesis.exists_mem E (fun i (z : BitString n) => z i)
    (fun _ => 0) (fun i _ => hp i)
  simp only [sum_const,smul_eq_mul,Nat.zero_add,mul_one] at h
  have hc : #E ≤ n := by simpa using card_le_univ E
  apply budget_iff _ (h.mono .rfl .rfl (Nat.add_le_add_right hc 1))
  intro z
  rw [Set.not_subset]
  simp only [decide_eq_true_eq,E,mem_filter,mem_univ,true_and,visible,Set.mem_ofPred_eq,and_comm]

variable {N : Set (Fin n) → Prop}

theorem size_of_losses (hm : Monotone N) :
    Moments.size (predicate N) ≤ Fintype.card (Losses N)*(n+2)+1 := by
  have hh := budget_all (fun T : Losses N => fun z => ¬ visible z ⊆ T.val)
    (fun T => positive_clause T.val)
  have h : Budget (fun z => N (visible z)) (Fintype.card (Losses N)*(n+2)+1) := by
    simpa only [← losses_iff hm] using hh
  exact Synthesis.complexity_le h

variable [Fintype I] [DecidableEq I] [Field K] {b : ℕ} {P : BinaryPool (Fin n) I J}

theorem size_of_rows (h : Realizes K P b N) :
    Moments.size (predicate N) ≤ Fintype.card I ^ Fintype.card I * (n+2)+1 :=
  (size_of_losses h.monotone).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.loss_rows) _)

theorem size_of_base (h : Realizes K P b N) :
    Moments.size (predicate N) ≤ (2*(b+1)) ^ (2*(b+1)) * (n+2)+1 :=
  (size_of_losses h.monotone).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h.loss_base) _)

end Quantified

end Switching

end QGCT.Cycles
