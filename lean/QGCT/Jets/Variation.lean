module

public import QGCT.Jets.Words

/-!
# Directional derivatives and Euler's identity
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

def variation (v : ℕ → ℝ) : List ℕ → Expr
  | [] => []
  | r::w => (v r,w) :: pref r (variation v w)

def derive (v : ℕ → ℝ) : Expr → Expr
  | [] => []
  | (c,w)::P => scaled c (variation v w) ++ derive v P

@[simp] theorem variation_nil (v : ℕ → ℝ) : variation v [] = [] := rfl
theorem variation_cons (v : ℕ → ℝ) (r : ℕ) (w : List ℕ) :
    variation v (r::w) = (v r,w) :: pref r (variation v w) := rfl

theorem reduce_derive (P : Expr) (v : ℕ → ℝ) (f : List ℕ → ℝ) :
    reduce (derive v P) f = reduce P (fun w => reduce (variation v w) f) := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    rcases e with ⟨c,w⟩
    rw [derive,reduce_append,reduce_scaled,ih,reduce_cons]

theorem variation_degree (v : ℕ → ℝ) (w : List ℕ) :
    ∀ e ∈ variation v w, e.2.length+1 = w.length := by
  induction w with
  | nil => simp
  | cons r w ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl|h
    · rfl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact congrArg Nat.succ (ih a ha)

theorem derive_degree (v : ℕ → ℝ) {P : Expr} {d : ℕ} (h : pureDeg (d+1) P) :
    pureDeg d (derive v P) := by
  induction P with
  | nil => simp [pureDeg,derive]
  | cons e P ih =>
    rcases e with ⟨c,w⟩
    have hw : w.length = d+1 := h _ List.mem_cons_self
    intro e he
    rcases List.mem_append.mp he with hl|hr
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
      exact Nat.succ.inj ((variation_degree v w a ha).trans hw)
    exact ih (fun _ hh => h _ (List.mem_cons_of_mem _ hh)) _ hr

theorem euler_word (v : ℕ → ℝ) (w : List ℕ) :
    reduce (variation v w) (product v) = (w.length : ℝ) * product v w := by
  induction w with
  | nil => simp
  | cons r w ih =>
    rw [variation_cons,reduce_cons,reduce_pref]
    simp only [product_cons,reduce_mul,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem euler (v : ℕ → ℝ) {P : Expr} {d : ℕ} (h : pureDeg d P) :
    value (derive v P) v = (d : ℝ) * value P v := by
  rw [value,reduce_derive,value,← reduce_mul]
  exact reduce_congr P fun e he => by rw [euler_word,h e he]

end QGCT.Jets
