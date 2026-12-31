module

public import QGCT.Quantum.CounterWeight

/-!
# Exact Hamiltonian answers whenever at most one pair is exceptional
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Counter

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Token QGCT.Quantum.Token.Node

variable {m : ℕ} {I P : Type} {X Y : I → P → Bool}
    {σ τ : Perm P} {u v : Node I P}

open scoped Classical

variable [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

def mark (I P : Type) [Fintype I] [Fintype P] :=
  (fixed I P).card + Fintype.card (I × P) + 1

omit [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] in
lemma digits_two (X Y : I → P → Bool) (i : I × P) :
    digitsAt X Y i = 2 ↔ X i.1 i.2 = true ∧ Y i.1 i.2 = true := by
  unfold digitsAt
  cases X i.1 i.2 <;> cases Y i.1 i.2 <;> decide

omit [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] in
lemma digits_le (X Y : I → P → Bool) (i : I × P) : digitsAt X Y i ≤ 2 := by
  unfold digitsAt
  cases X i.1 i.2 <;> cases Y i.1 i.2 <;> decide

lemma one_sum (i : I × P) (h : ∀ j, j ≠ i → digitsAt X Y j = 1) :
    (∑ j, digitsAt X Y j) + 1 = Fintype.card (I × P) + digitsAt X Y i := by
  have he (j : I × P) :
      digitsAt X Y j + (if i = j then 1 else 0) =
        1 + (if i = j then digitsAt X Y i else 0) := by
    by_cases hn : i = j
    · subst j;simp [add_comm]
    simp [hn,h j (Ne.symm hn)]
  have hs := sum_congr (s₂:=univ) rfl (fun j _ => he j)
  simpa only [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),sum_const,
    card_univ,smul_eq_mul,mul_one] using hs

theorem one_exception (g : Node I P ≃ Fin m) (hσ : σ.IsCycleOn Set.univ)
    (i : I × P) (h : ∀ j, j ≠ i → digitsAt X Y j = 1) :
    accepts (mark I P) (matrix g σ X Y) = directedHamiltonian m (matrix g σ X Y) := by
  have hm : (∃ i p, X i p = true ∧ Y i p = true) ↔ digitsAt X Y i = 2 := by
    constructor
    · rintro ⟨j,p,hx,hy⟩
      have he := (digits_two X Y (j,p)).mpr ⟨hx,hy⟩
      by_cases hn : (j,p) = i
      · exact hn ▸ he
      exact (by have := h _ hn;omega)
    intro he
    exact ⟨_,_,(digits_two X Y i).mp he⟩
  apply Bool.eq_iff_iff.mpr
  rw [accepts,decide_eq_true_eq,matrix_iff g σ hσ,hm,table_count,mark]
  have := one_sum i h
  have := digits_le X Y i
  omega

end QGCT.Quantum.Counter
