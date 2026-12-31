module

public import QGCT.Jets.Integral

/-!
# Polynomial tests written as finite lists of words

A word records derivative orders with repetitions. The order in
which factors are written will have no effect on evaluation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

abbrev Expr := List (ℝ × List ℕ)

def reduce : Expr → (List ℕ → ℝ) → ℝ
  | [], _ => 0
  | (c,w)::P, f => c * f w + reduce P f

def product (v : ℕ → ℝ) (w : List ℕ) := (w.map v).prod
def value (P : Expr) (v : ℕ → ℝ) := reduce P (product v)
def pureDeg (d : ℕ) (P : Expr) := ∀ e ∈ P, e.2.length = d

@[simp] theorem product_nil (v : ℕ → ℝ) : product v [] = 1 := rfl
@[simp] theorem product_cons (v : ℕ → ℝ) (r : ℕ) (w : List ℕ) :
    product v (r::w) = v r * product v w := rfl

@[simp] theorem reduce_nil (f : List ℕ → ℝ) : reduce [] f = 0 := rfl
@[simp] theorem reduce_cons (P : Expr) (c : ℝ) (w : List ℕ) (f : List ℕ → ℝ) :
    reduce ((c,w)::P) f = c * f w + reduce P f := rfl

theorem reduce_append (P Q : Expr) (f : List ℕ → ℝ) :
    reduce (P++Q) f = reduce P f + reduce Q f := by
  induction P with
  | nil => simp
  | cons e P ih => rcases e with ⟨c,w⟩; simp [ih,add_assoc]

theorem reduce_congr (P : Expr) {f g : List ℕ → ℝ} (h : ∀ e ∈ P, f e.2 = g e.2) :
    reduce P f = reduce P g := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    rcases e with ⟨c,w⟩
    exact congrArg₂ (· + ·) (congrArg (c * ·) (h _ List.mem_cons_self))
      (ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha)))

theorem reduce_zero (P : Expr) {f : List ℕ → ℝ} (h : ∀ e ∈ P, f e.2 = 0) :
    reduce P f = 0 := by
  rw [reduce_congr P (g := fun _ => 0) h]
  clear h
  induction P with
  | nil => rfl
  | cons e P ih => rcases e with ⟨c,w⟩; simp [ih]

theorem reduce_add (P : Expr) (f g : List ℕ → ℝ) :
    reduce P (fun w => f w + g w) = reduce P f + reduce P g := by
  induction P with
  | nil => simp
  | cons e P ih => rcases e with ⟨c,w⟩; simp only [reduce_cons,ih]; ring

theorem reduce_mul (P : Expr) (a : ℝ) (f : List ℕ → ℝ) :
    reduce P (fun w => a * f w) = a * reduce P f := by
  induction P with
  | nil => simp
  | cons e P ih => rcases e with ⟨c,w⟩; simp only [reduce_cons,ih]; ring

def pref (r : ℕ) (P : Expr) : Expr := P.map fun e => (e.1,r::e.2)
def scaled (a : ℝ) (P : Expr) : Expr := P.map fun e => (a*e.1,e.2)

theorem reduce_pref (P : Expr) (r : ℕ) (f : List ℕ → ℝ) :
    reduce (pref r P) f = reduce P (fun w => f (r::w)) := by
  induction P with
  | nil => rfl
  | cons e P ih => rcases e with ⟨c,w⟩; simp [pref] at ih ⊢; rw [ih]

theorem reduce_scaled (P : Expr) (a : ℝ) (f : List ℕ → ℝ) :
    reduce (scaled a P) f = a * reduce P f := by
  induction P with
  | nil => simp [scaled]
  | cons e P ih =>
    rcases e with ⟨c,w⟩
    unfold scaled at ih ⊢
    simp only [List.map_cons,reduce_cons,ih]
    ring

theorem reduce_limit (P : Expr) {f : ℕ → List ℕ → ℝ} {g : List ℕ → ℝ}
    (h : ∀ w, Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    Tendsto (fun n => reduce P (f n)) atTop (𝓝 (reduce P g)) := by
  induction P with
  | nil => exact tendsto_const_nhds
  | cons e P ih => rcases e with ⟨c,w⟩; exact ((h w).const_mul c).add ih

theorem reduce_has (P : Expr) {f : ℕ → List ℕ → ℝ} {g : List ℕ → ℝ}
    (h : ∀ w, HasSum (fun n => f n w) (g w)) :
    HasSum (fun n => reduce P (f n)) (reduce P g) := by
  induction P with
  | nil => exact hasSum_zero
  | cons e P ih => rcases e with ⟨c,w⟩; exact ((h w).mul_left c).add ih

end QGCT.Jets
