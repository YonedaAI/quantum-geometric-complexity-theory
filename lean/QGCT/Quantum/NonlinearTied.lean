module

public import QGCT.Quantum.NonlinearFibers

/-!
# Controlling an affine gate from a large fiber of one parent
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

variable {I : Type} {P Q R : (I → Bool) → Bool}
    {x y z : I → Bool} {b c : Bool}

open scoped Classical

variable [Fintype I]

/-- The child is unary in the parent, or it is an affine signal whose value
is fixed on a whole quarter-sized fiber of the parent. -/
def Tied (P Q : (I → Bool) → Bool) :=
  Unary P Q ∨ (Affine Q ∧ ∃ b, Heavy P b ∧ Frozen P b Q)

lemma Tied.refl (P : (I → Bool) → Bool) : Tied P P := .inl (.refl _)

lemma Tied.after (h : Tied P Q) (g : Unary Q R) : Tied P R := by
  rcases h with h | ⟨a,b,u,v⟩
  · exact .inl (h.trans g)
  exact .inr ⟨g.affine a,b,u,fun x y ex ey => g x y (v x y ex ey)⟩

lemma Tied.trans (h : Tied P Q) (g : Tied Q R) : Tied P R := by
  rcases g with g | ⟨a,b,u,v⟩
  · exact h.after g
  by_cases aq : Affine Q
  · exact h.after (v.unary aq a u)
  have up := h.resolve_right fun e => aq e.1
  have uq := up.converse fun e => aq e.affine
  obtain ⟨x,hx⟩ := u.exists
  have he (y : I → Bool) : P y = P x ↔ Q y = b := by
    rw [← hx]
    exact ⟨up _ _,uq _ _⟩
  refine .inr ⟨a,P x,?_,fun y z ey ez => v _ _ ((he _).mp ey) ((he _).mp ez)⟩
  have hf : fiber P (P x) = fiber Q b := by ext y; simp only [fiber_iff,he]
  unfold Heavy
  rwa [hf]

lemma Affine.tied_of_cover (a : Affine R) (b : Bool)
    (h : ∀ x, R x = b ↔ P x = b ∨ Q x = b) : Tied P R ∨ Tied Q R := by
  by_cases c : Constant R
  · exact .inl (.inl (c.after _))
  have hf : fiber R b = fiber P b ∪ fiber Q b := by
    ext x
    simp only [fiber_iff, mem_union, h]
  have hi := a.half c b
  rw [hf] at hi
  have hsum := card_union_le (fiber P b) (fiber Q b)
  by_cases hp : Heavy P b
  · exact .inl (.inr ⟨a,b,hp,fun x y ex ey =>
      ((h _).mpr (.inl ex)).trans ((h _).mpr (.inl ey)).symm⟩)
  have hq : Heavy Q b := by unfold Heavy at *; omega
  exact .inr (.inr ⟨a,b,hq,fun x y ex ey =>
    ((h _).mpr (.inr ex)).trans ((h _).mpr (.inr ey)).symm⟩)


end QGCT.Quantum.Nonlinear
