module

public import QGCT.Swap.Sampling

/-!
# Separating all three panel variants with two smaller parity functions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach Calibrated)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

open PolynomialPanel
open Triples.Front
namespace Sampling

def weight (x : Word) :=
  orientation (x[7]?.getD false) - orientation (x[23]?.getD false)

theorem weight_cost (d : ℕ) : Low (length d) 1 weight := by
  have hu (i : Fin (length d)) : Low (length d) 1 (fun x => orientation (x[i.val]?.getD false)) :=
    Low.local_term ⟨{i},by simp,fun x y _ _ h => by dsimp only; rw [h _ (mem_singleton_self i)]⟩
  have hn := enclosing d
  exact (hu ⟨7,by omega⟩).sub (hu ⟨23,by omega⟩)

theorem control (v : BitString d) :
    weight (word v 1) = 2 ∧ weight (word v 2) = 0 ∧ weight (word v 4) = -2 := by
  have hw (i) (hi : lane i) : weight (word v i) = weight (startBits i) := by
    rw [← restrict_word v hi,weight,branch_before (by decide : 7 < 24),
      branch_before (by decide : 23 < 24)]
    rfl
  rw [hw 1 (.inl rfl),hw 2 (.inr (.inl rfl)),hw 4 (.inr (.inr rfl))]
  change (1:ℝ) - (-1) = 2 ∧ (-1:ℝ) - (-1) = 0 ∧ (-1:ℝ) - 1 = -2
  norm_num

def blend (a b : Bool) (w : ℝ) :=
  decide (0 < orientation a * w + orientation b)

theorem blends (a b : Bool) : blend a b 2 = a ∧ blend a b 0 = b ∧ blend a b (-2) = !a := by
  cases a <;> cases b <;> norm_num [blend,orientation]

def model (P : Sampling d) (S : Finset (Fin d)) (x : Word) :=
  blend (P.part S x) (P.part Sᶜ x) (weight x)

theorem classifier (P : Sampling d) (S : Finset (Fin d))
    (hs : S.card + 1 ≤ k) (ht : Sᶜ.card ≤ k) :
    Threshold (P.model S) (length d) k := by
  obtain ⟨m,g,hg,he⟩ := (((P.cost S).mul (weight_cost d)).mono hs).add ((P.cost Sᶜ).mono ht)
  refine ⟨m,g,hg,fun x hx => ?_⟩
  rw [model,blend,decide_eq_true_eq,← he _ hx]

theorem pattern (P : Sampling d) (S : Finset (Fin d)) (v : BitString d) :
    Pattern (P.model S) v := by
  obtain ⟨h₁,h₂,h₄⟩ := control v
  let a := ∑ i ∈ S, v i
  let b := ∑ i ∈ Sᶜ, v i
  have ht : (bitParity v ^^ a) = b := by
    rw [bitParity,← sum_add_sum_compl S v,Bool.add_eq_xor]
    change (a ^^ b ^^ a) = b
    cases a <;> cases b <;> decide
  obtain ⟨h,h',h''⟩ := blends a b
  refine ⟨a,?_,?_,?_⟩
  · simp only [model,part,P.input v (.inl rfl),h₁]; exact h
  · simp only [model,part,P.input v (.inr (.inl rfl)),h₂,ht]; exact h'
  simp only [model,part,P.input v (.inr (.inr rfl)),h₄]; exact h''

end Sampling
end QGCT.Swap
