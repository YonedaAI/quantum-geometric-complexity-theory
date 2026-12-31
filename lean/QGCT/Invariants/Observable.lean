module

public import QGCT.Invariants.Joint
public import QGCT.Marked.Reflection

/-!
# Mixed trace as a polynomial of controlled degree
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset MvPolynomial

namespace QGCT.Invariants

open QGCT.Marked

variable (W : Type*)

def symbol (b : Bool) : Matrix W W (Form W) := .of fun i j => X (b,i,j)

variable [Fintype W] [DecidableEq W]

def sensory (k : ℕ) : Form W :=
  C (1/2 : ℂ) * (symbol W false ^ k).trace +
  C (-1/2 : ℂ) * (symbol W true * symbol W false ^ k).trace

variable {W} {A B : Operator W} {d e : ℕ}

theorem decode (A B : Operator W) (k : ℕ) :
    measure A B (sensory W k) = joint B (A ^ k) := by
  have ht (M : Matrix W W (Form W)) :
      measure A B M.trace = (M.map (measure A B)).trace := by
    simp [Matrix.trace,map_sum]
  have hu : (symbol W false).map (measure A B) = A := by
    ext i j
    simp [symbol,measure,coords]
  have hb : (symbol W true).map (measure A B) = B := by
    ext i j
    simp [symbol,measure,coords]
  rw [sensory,map_add,map_mul,map_mul (measure A B) (C _),ht,ht,
    Matrix.map_mul,Matrix.map_pow,hu,hb,joint,measure,eval_C,eval_C]
  ring

theorem change_power (G : GL W ℂ) (A : Operator W) (k : ℕ) :
    change G A ^ k = change G (A ^ k) := by
  induction k with
  | zero => simp [change]
  | succ k ih =>
    rw [pow_succ,ih,pow_succ]
    simp only [change,Matrix.mul_assoc,← Matrix.mul_assoc (G⁻¹).val G.val,Units.inv_mul,one_mul]

theorem invariant (k : ℕ) : Invariant (sensory W k) := by
  intro G M N
  rw [decode,decode,change_power]
  exact joint_conjugate G N _

def Limited (M : Matrix W W (Form W)) (d : ℕ) := ∀ i j, (M i j).totalDegree ≤ d

omit [DecidableEq W] in
theorem Limited.mul {M N : Matrix W W (Form W)} (hm : Limited M d) (hn : Limited N e) :
    Limited (M * N) (d+e) := by
  intro i j
  rw [Matrix.mul_apply]
  exact totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans
    (Nat.add_le_add (hm i k) (hn k j))

omit [DecidableEq W] in
theorem Limited.trace {M : Matrix W W (Form W)} (hm : Limited M d) :
    M.trace.totalDegree ≤ d :=
  totalDegree_finsetSum_le fun i _ => hm i i

omit [Fintype W] [DecidableEq W] in
theorem letter (b : Bool) : Limited (symbol W b) 1 := by
  intro i j
  simp [symbol]

theorem length (b : Bool) (k : ℕ) : Limited (symbol W b ^ k) k := by
  induction k with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul (letter b)

theorem sensory_degree (k : ℕ) : (sensory W k).totalDegree ≤ k + 1 := by
  have ha := (length (W := W) false k).trace
  have hb := ((letter true).mul (length (W := W) false k)).trace
  unfold sensory
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_mul _ _).trans ?_))
  · rw [totalDegree_C,zero_add]
    exact ha.trans (Nat.le_succ _)
  · rw [totalDegree_C,zero_add,add_comm]
    exact hb

end QGCT.Invariants
