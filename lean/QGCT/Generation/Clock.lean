module

public import QGCT.Generation.Reverse

/-!
# Exact word lengths in the original matrix generators
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset

namespace QGCT.Generation

open QGCT.Marked

variable {n : ℕ} [NeZero n] {W : Type*} [Fintype W] [DecidableEq W]
  {U : Matrix W W ℂ} {v : W → ℂ}

def letters (A B : Matrix W W ℂ) : Option Unit → Matrix W W ℂ
  | none => B
  | some _ => A

def both (A B : Matrix W W ℂ) : Option Bool → Matrix W W ℂ
  | none => B
  | some true => Aᴴ
  | some false => A

def lengthSet {α : Type*} (X : α → Matrix W W ℂ) :=
  {d : ℕ | Submodule.span ℂ {M | ∃ l : List α, l.length ≤ d ∧ (l.map X).prod = M} = ⊤}

theorem plain {α : Type*} (X : α → Matrix W W ℂ) :
    lengthSet X = {d | budget X (fun _ => 1) d = ⊤} := by
  have h (l : List α) : spend (fun _ => 1) l = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change 1 + spend (fun _ => 1) l = _
      rw [ih,List.length_cons,add_comm]
  simp only [lengthSet,budget,h,run]

theorem lengths (hn : 2 ≤ n) (hc : Fintype.card W = n) (hu : Uᴴ * U = 1)
    (hv : Invariants.Cyclic U v n) :
    IsLeast (lengthSet (letters U (reflection v))) (2*n-2) ∧
    IsLeast (lengthSet (both U (reflection v))) n := by
  have hu' : turns U (1 : ZMod n) = U := by
    rw [turns,ZMod.val_one'' (by omega),pow_one]
  have ha : turns U (-1 : ZMod n) = Uᴴ := by
    rw [← (regular_cycle hc hu hv).adjoint,hu']
  have hf : letters U (reflection v) = controls (turns U) v (forward n) := by
    funext x
    cases x
    · rfl
    exact hu'.symm
  have hb : both U (reflection v) = controls (turns U) v (reversible n) := by
    funext x
    cases x
    · rfl
    next b =>
      cases b
      · exact hu'.symm
      exact ha.symm
  have cf : (fun _ : Option Unit => (1:ℕ)) = charge (forward n) 1 := by
    funext x; cases x <;> rfl
  have cb : (fun _ : Option Bool => (1:ℕ)) = charge (reversible n) 1 := by
    funext x; cases x <;> rfl
  rw [plain,plain,hf,hb,cf,cb]
  exact ⟨forward_price hn hc hu hv,reverse_price hn hc hu hv⟩

end QGCT.Generation
