module

public import QGCT.Rotor.Ball
public import QGCT.Rotor.Norm

/-!
# Exact finite replay in a prescribed word budget

No completeness or separability of the ambient inner product space
is needed. The matrix norm inequality follows by replaying its
finitely many output rows together.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Rotor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {I O : Type*} [Fintype I] [Fintype O]

def longest : List (Term I) → ℕ
  | [] => 0
  | t::l => max t.letters.length (longest l)

def depth (p : Test I O) := univ.sup fun j => longest (p j)

variable (A : Experiment E) (v : I → E) (L : ℕ)

def start (i : I) : ball A v L := ⟨v i,start_mem A v i L⟩

def model := compress A (ball A v L)

theorem replay_word (i : I) (w : List Bool) (h : w.length ≤ L) :
    (run (model A v L) (start A v L i) w).val = run A (v i) w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    let y : ball A v L := ⟨run A (v i) (b::w), reached A v i _ h⟩
    let x := run (model A v L) (start A v L i) w
    have hh : A.op b x.val = y.val := by
      change A.op b (run (model A v L) (start A v L i) w).val = A.op b (run A (v i) w)
      rw [ih (by simp at h; omega)]
    exact congrArg Subtype.val (preserve A _ b hh)

theorem replay_row (l : List (Term I)) (h : longest l ≤ L) :
    (row (model A v L) (start A v L) l).val = row A v l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [longest,max_le_iff] at h
    rw [row,row,Submodule.coe_add,Submodule.coe_smul_of_tower,replay_word _ _ _ _ _ h.1,ih h.2]

theorem same_energy (p : Test I O) (h : depth p ≤ L) :
    energy (act (model A v L) p (start A v L)) = energy (act A p v) := by
  apply sum_congr rfl
  intro i hi
  have hl : longest (p i) ≤ L := (le_sup (f := fun j => longest (p j)) hi).trans h
  change ‖(row (model A v L) (start A v L) (p i)).val‖^2 = ‖row A v (p i)‖^2
  rw [replay_row _ _ _ _ hl]

theorem simulate (p : Test I O) {C : ℝ} (h : depth p ≤ L)
    (hb : Bounds (model A v L) p C) : energy (act A p v) ≤ C * energy v := by
  rw [← same_energy A v L p h]
  exact hb (start A v L)

theorem universal {p : Test I O} {C : ℝ} (h : CircleBound p C) :
    Bounds A p C := by
  intro x
  exact simulate A x (depth p) p le_rfl (finite_norm h _)

end QGCT.Rotor
