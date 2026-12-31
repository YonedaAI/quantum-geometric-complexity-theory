module

public import QGCT.Factorization.Descent
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Balanced Euclidean factorizations and ordered minors
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Factorization

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {T I J : Type*} [LinearOrder T] [Fintype T]
variable {m k : ℕ} {ε δ B : ℝ}

theorem energy_finite (x y : T → H)
    (hs : ∀ i j, i < j → |⟪x i,y j⟫| ≤ ε ∧ 1-ε ≤ ⟪x j,y i⟫)
    (hm : 2*ε < m*δ) (hd : 2*δ ≤ 1-2*ε)
    (hB : ∀ i, ‖x i‖^2 + ‖y i‖^2 ≤ B)
    (hk : radix m ^ k ≤ Fintype.card T) : k*δ ≤ 4*B := by
  let e := Fintype.orderIsoFinOfCardEq T rfl
  let lift (z : T → H) (i : ℕ) := if h : i < Fintype.card T then z (e ⟨i,h⟩) else 0
  have ho : Ordered (lift x) (lift y) (Fintype.card T) ε := by
    intro i j h hj
    simp only [lift,dite_eq_left hj,dite_eq_left (h.trans hj)]
    exact hs _ _ (e.strictMono h)
  exact energy ho hm hd (by
    intro i hi
    simp only [lift,dite_eq_left hi]
    exact hB _) hk

/-- Finite Hilbert-space factorization with a uniform bound on each squared norm. -/
def Budget (A : Matrix I J ℝ) (B : ℝ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (x : I → EuclideanSpace ℝ S) (y : J → EuclideanSpace ℝ S),
    (∀ i j, ⟪x i,y j⟫ = A i j) ∧ (∀ i, ‖x i‖^2 ≤ B) ∧ (∀ j, ‖y j‖^2 ≤ B)

theorem minor {A : Matrix I J ℝ} (h : Budget A B)
    (r : T → I) (s : T → J)
    (hs : ∀ i j, i < j → |A (r i) (s j)| ≤ ε ∧ 1-ε ≤ A (r j) (s i))
    (hm : 2*ε < m*δ) (hd : 2*δ ≤ 1-2*ε)
    (hk : radix m ^ k ≤ Fintype.card T) : k*δ ≤ 8*B := by
  obtain ⟨S,f,x,y,hxy,hx,hy⟩ := h
  have he := energy_finite (x ∘ r) (y ∘ s)
    (by simpa only [Function.comp_apply,hxy] using hs) hm hd
    (fun i => add_le_add (hx (r i)) (hy (s i))) hk
  linarith only [he]
end QGCT.Factorization
