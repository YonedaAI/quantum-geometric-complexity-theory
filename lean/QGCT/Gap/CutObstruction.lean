module

public import QGCT.Gap.CutTrim

/-!
# Local obstructions against a weighted collection of gates

Given any finite list of proposed gate applications and nonnegative
weights, one test pool separates the target while violating at most
a prescribed fraction of the proposed binary gate weight. Constants
and negations always preserve the test pool.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Branch

variable {n m b c d N : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f : BooleanFunction n} {i : Fin n}

variable {Ω I : Type} [Fintype Ω] [Fintype I] {Q : Ω → Check n}

def Violation (A : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n) : Prop :=
  (∀ i, v i ∈ A) ∧ applyGate o v ∉ A

structure Separates (A : Pool n) (f : BooleanFunction n) : Prop where
  initial : inputs n ⊆ A
  miss : f ∉ A
  constant (a : Bool) : (fun _ => a) ∈ A
  neg {g : BooleanFunction n} : g ∈ A → (fun x => !(g x)) ∈ A

theorem Family.safe (h : Family b f Q) (j : Ω) (o : Op) (ho : binary o = 0)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, ¬Q j (v i)) :
    ¬ Q j (applyGate o v) := by
  intro hq
  have he := h.loss o v
  rw [ho,Nat.mul_zero] at he
  exact (Nat.not_le_of_gt (card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hv,hq⟩⟩)) he

theorem Family.separates (h : Family b f Q) (j : Ω) : Separates (pass (Q j)) f := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact h.legal.free j i
  · exact fun ht => ht (h.hit j)
  · intro a
    exact h.safe j (.const a) rfl Fin.elim0 (fun i => Fin.elim0 i)
  intro g hg
  exact h.safe j .not rfl (fun _ => g) (fun _ => hg)

theorem Family.misses (h : Family b f Q) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) :
    ∑ j, Coverage.ind (Violation (pass (Q j)) o v) ≤ (b:ℝ)*binary o := by
  have hh : #{j | Violation (pass (Q j)) o v} ≤ b*binary o := by
    simpa [Violation,pass] using h.loss o v
  simp only [Coverage.ind,sum_boole]
  exact_mod_cast hh

def violationWeight (A : Pool n) (o : I → Op)
    (v : ∀ j, Fin (signature.Arity (o j)) → BooleanFunction n) (w : I → ℝ) :=
  ∑ j, w j * Coverage.ind (Violation A (o j) (v j))

def weight (o : I → Op) (w : I → ℝ) := ∑ j, w j * (binary (o j):ℝ)

theorem Family.local_bound (h : Family b f Q) (o : I → Op)
    (v : ∀ j, Fin (signature.Arity (o j)) → BooleanFunction n)
    (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∑ i, violationWeight (pass (Q i)) o v w ≤ b*weight o w := by
  unfold violationWeight weight
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_sum,mul_left_comm (b:ℝ)]
  exact mul_le_mul_of_nonneg_left (h.misses _ _) (hw j)

theorem Family.adversary (h : Family b f Q) [Nonempty Ω] (o : I → Op)
    (v : ∀ j, Fin (signature.Arity (o j)) → BooleanFunction n)
    (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∃ A, Separates A f ∧ (Fintype.card Ω:ℝ) * violationWeight A o v w ≤ b*weight o w := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => violationWeight (pass (Q i)) o v w) univ_nonempty
  refine ⟨_,h.separates i,le_trans ?_ (h.local_bound o v w hw)⟩
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) hi

end QGCT.Gap.Slices.Cut.Cover
