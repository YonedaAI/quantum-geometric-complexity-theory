module

public import QGCT.Quantum.SatFlowPermutation
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalAndreev

/-!
# Address layout and three kinds of clauses
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

structure Layout (b d a z c : ℕ) where
  locate : (Fin d ⊕ Fin a ⊕ Fin z) ≃ Fin b
  value : BitString d ≃ Fin c

variable (S : Layout b d a z c)

def layout (h : b = d + (a+z)) (hc : c = 2^d) : Layout b d a z c where
  locate := ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr h.symm)
  value := (BitString.equivFin d).trans (finCongr hc.symm)

def Layout.low (i : Fin d) := S.locate (.inl i)

def Layout.left (i : Fin a) := S.locate (.inr (.inl i))

def Layout.right (i : Fin z) := S.locate (.inr (.inr i))

def Layout.merge (w : BitString d) (u : BitString a) (v : BitString z) : BitString b :=
  fun i => Sum.elim w (Sum.elim u v) (S.locate.symm i)

lemma Layout.merge_split (y : BitString b) :
    S.merge (y ∘ S.low) (y ∘ S.left) (y ∘ S.right) = y := by
  funext i
  obtain ⟨i,rfl⟩ := S.locate.surjective i
  rw [Layout.merge,S.locate.symm_apply_apply]
  rcases i with i|i|i <;> rfl

variable {V : Type}

def imply (f : Fin n → V) (x : BitString n) (v : V) (t : Bool) : Clause V :=
  (v,t) :: univ.toList.map fun i => (f i, !(x i))

lemma imply_eval (f : Fin n → V) (x : BitString n) (v : V) (t : Bool) (σ : V → Bool) :
    (imply f x v t).eval σ = true ↔ (σ ∘ f = x → σ v = t) := by
  simp only [imply,Clause.eval_eq_true_iff,List.mem_cons,List.mem_map,mem_toList,mem_univ,
    true_and]
  constructor
  · rintro ⟨l,hl,he⟩ h
    rcases hl with rfl | ⟨i,rfl⟩
    · exact he
    have hu : σ (f i) = x i := congrFun h i
    simp [hu] at he
  intro h
  by_cases he : σ ∘ f = x
  · exact ⟨_,.inl rfl,h he⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact ⟨_,.inr ⟨i,rfl⟩,by
    change σ (f i) = !(x i)
    change σ (f i) ≠ x i at hi
    cases h : x i <;> simp [h] at hi ⊢ <;> assumption⟩

def xorStep (i j k : V) (r s : Bool) : Clause V :=
  [(i,!r),(j,!s),(k,r ^^ s)]

lemma xorStep_eval (i j k : V) (σ : V → Bool) :
    (∀ r s, (xorStep i j k r s).eval σ = true) ↔ σ k = (σ i ^^ σ j) := by
  simp only [xorStep,Clause.eval_cons,Clause.eval_nil,Literal.eval_mk]
  cases σ i <;> cases σ j <;> cases σ k <;> decide

def force (i j k : V) : Clause V := [(i,false),(j,false),(k,true)]

lemma force_eval (i j k : V) (σ : V → Bool) :
    (force i j k).eval σ = true ↔ (σ i = true → σ j = true → σ k = true) := by
  simp only [force,Clause.eval_cons,Clause.eval_nil,Literal.eval_mk]
  cases σ i <;> cases σ j <;> cases σ k <;> decide

end QGCT.Quantum.SatWeave
