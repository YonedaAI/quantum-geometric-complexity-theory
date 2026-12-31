module

public import QGCT.Tomography.Swap

/-!
# A dimension-optimal common dilation of two transition tables

For each generator take the Gram matrix of the input states and
their images. The two diagonals are the same and the two off-diagonal
blocks are the mixed measurements.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Tomography

open QGCT.Rotor Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {J : Type*} (G : Matrix J J ℂ) (H : Bool → Matrix J J ℂ)

def double (G K : Matrix J J ℂ) : Matrix (Bool × J) (Bool × J) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then G p.2 q.2 else K p.2 q.2

def Mixed (A : Experiment E) (x : J → E) :=
  gram ℂ x = G ∧ ∀ b i j, ⟪x i,A.op b (x j)⟫_ℂ = H b i j

def pairVec (A : Experiment E) (x : J → E) (b : Bool) (p : Bool × J) :=
  if p.1 then A.op b (x p.2) else x p.2

variable {G H}

theorem doubled {A : Experiment E} {x : J → E} (h : Mixed G H A x) (b : Bool) :
    gram ℂ (pairVec A x b) = double G (H b) := by
  obtain ⟨rfl,h⟩ := h
  ext ⟨c,i⟩ ⟨d,j⟩
  cases c <;> cases d <;>
    simp [gram_apply,pairVec,double,A.symm,h,A.twice]

variable [Fintype J] {K : Matrix J J ℂ} {d : ℕ}

theorem align_double {x : J → Register d} (hx : gram ℂ x = G)
    (h : (double G K).PosSemidef ∧ (double G K).rank ≤ d) :
    ∃ y : J → Register d, Paired x y ∧ ∀ i j, ⟪x i,y j⟫_ℂ = K i j := by
  obtain ⟨v,hv⟩ := positive_rank.mpr h
  have hh (a b : Bool) (i j : J) :
      ⟪v (a,i),v (b,j)⟫_ℂ = if a = b then G i j else K i j :=
    congrArg (fun M => M (a,i) (b,j)) hv
  have h₀ : gram ℂ (fun i => v (false,i)) = gram ℂ x := by
    rw [hx]
    ext i j
    exact (hh false false i j).trans (ite_eq_left rfl)
  obtain ⟨U,hu⟩ := align h₀
  let y := fun i => U (v (true,i))
  have h₁ (i j : J) : ⟪x i,y j⟫_ℂ = K i j := by
    rw [← hu i]
    exact (U.inner_map_map _ _).trans ((hh false true i j).trans (ite_eq_right Bool.false_ne_true))
  refine ⟨y,⟨?_,?_⟩,h₁⟩
  · intro i j
    rw [← hu i,← hu j]
    simp only [y,U.inner_map_map,hh,ite_true]
  intro i j
  rw [h₁,← hu j]
  exact ((U.inner_map_map _ _).trans ((hh true false i j).trans (ite_eq_right (by decide : true ≠ false)))).symm

theorem two_tables :
    (∃ (A : Experiment (Register d)) (x : J → Register d), Mixed G H A x) ↔
      ∀ b, (double G (H b)).PosSemidef ∧ (double G (H b)).rank ≤ d := by
  constructor
  · rintro ⟨A,x,h⟩ b
    exact positive_rank.mp ⟨_,doubled h b⟩
  intro h
  obtain ⟨z,hz⟩ := positive_rank.mpr (h false)
  let x := fun i => z (false,i)
  have hx : gram ℂ x = G := by
    ext i j
    exact congrArg (fun M => M (false,i) (false,j)) hz
  choose y hp hm using fun b => align_double hx (h b)
  refine ⟨realize (fun _ => x) y,x,hx,fun b i j => ?_⟩
  rw [realize_eq (a := fun _ => x) hp b j]
  exact hm b i j

end QGCT.Tomography
