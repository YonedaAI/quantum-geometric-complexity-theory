module

public import QGCT.Quantum.SatNeighborRectangle

/-!
# A formula certificate for nonuniform amplitudes

This lifts the matching and two-side partition argument in CSLib Frontier’s
Khrapchenko theorem to arbitrary real weights and abstract leaf estimates.
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum
open scoped Classical BigOperators

variable {n L : ℕ} {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}
    {P Q : Finset (BitString n)}
def Certified (W : BitString n → BitString n → ℝ) (p : BitString n → ℝ)
    (P Q : Finset (BitString n)) (l : ℕ) : Prop :=
  rectangle W P Q ^ 2 ≤ l * (energy p P * energy p Q)

lemma Certified.swap {l : ℕ} (hs : ∀ x y, W x y = W y x)
    (h : Certified W p P Q l) : Certified W p Q P l := by
  rw [Certified,rectangle_swap hs Q P,mul_comm (energy p Q)]
  exact h

lemma merge {l s : ℕ} (g : BitString n → Prop) [DecidablePred g] (h : Certified W p (P.filter g) Q l)
    (k : Certified W p (P.filter fun x => ¬ g x) Q s) : Certified W p P Q (l+s) := by
  have he := sq_add (Nat.cast_nonneg (α:=ℝ) l) (Nat.cast_nonneg (α:=ℝ) s)
    (mul_nonneg (energy_nonneg _ _) (energy_nonneg _ _))
    (mul_nonneg (energy_nonneg _ _) (energy_nonneg _ _)) h k
  rw [rectangle_split,← add_mul,energy_split] at he
  rw [Certified,Nat.cast_add]
  exact he

/-- Weighted form of Khrapchenko's formula argument. Only the leaf
certificate and symmetry need to be checked for a new adversary.
In particular signed W is allowed here. -/
theorem certify (hs : ∀ x y, W x y = W y x) (hl : LeafBound W p)
    (F : Formula signature n) (hP : ∀ x ∈ P, F.eval interpretation x = true)
    (hQ : ∀ y ∈ Q, F.eval interpretation y = false) :
    Certified W p P Q F.leafSize := by
  induction F generalizing P Q with
  | input i =>
    rw [Certified,Formula.leafSize_input,Nat.cast_one,one_mul]
    exact hl i P Q hP hQ
  | gate op F ih =>
    cases op with
    | const c =>
      rcases P.eq_empty_or_nonempty with h | ⟨x,hx⟩
      · simp [Certified,h,rectangle,energy]
      rcases Q.eq_empty_or_nonempty with h | ⟨y,hy⟩
      · simp [Certified,h,rectangle,energy]
      exact Bool.noConfusion ((hP x hx).symm.trans (hQ y hy))
    | not =>
      rw [Formula.leafSize_gate,Fin.sum_univ_one]
      apply Certified.swap hs
      exact ih 0 (fun x h => by simpa [interpretation] using hQ x h)
        (fun x h => by simpa [interpretation] using hP x h)
    | and =>
      rw [Formula.leafSize_gate,Fin.sum_univ_two]
      apply Certified.swap hs
      have hp (x) (h : x ∈ P) : (F 0).eval interpretation x = true ∧
          (F 1).eval interpretation x = true := by simpa [interpretation] using hP x h
      apply merge (fun y => (F 0).eval interpretation y = false)
      · apply Certified.swap hs
        exact ih 0 (fun _ h => (hp _ h).1) (fun _ h => (mem_filter.mp h).2)
      apply Certified.swap hs
      refine ih 1 (fun _ h => (hp _ h).2) (fun y h => ?_)
      obtain ⟨hy,he⟩ := mem_filter.mp h
      simpa [interpretation,Bool.eq_true_of_not_eq_false he] using hQ y hy
    | or =>
      rw [Formula.leafSize_gate,Fin.sum_univ_two]
      have hq (y) (h : y ∈ Q) : (F 0).eval interpretation y = false ∧
          (F 1).eval interpretation y = false := by simpa [interpretation] using hQ y h
      apply merge (fun x => (F 0).eval interpretation x = true)
      · exact ih 0 (fun _ h => (mem_filter.mp h).2) (fun _ h => (hq _ h).1)
      refine ih 1 (fun x h => ?_) (fun _ h => (hq _ h).2)
      obtain ⟨hx,he⟩ := mem_filter.mp h
      simpa [interpretation,Bool.eq_false_of_not_eq_true he] using hP x hx

end QGCT.Quantum.SatNeighbor
