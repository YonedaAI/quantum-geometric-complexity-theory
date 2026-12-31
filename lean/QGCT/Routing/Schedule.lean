module

public import QGCT.Routing.Contact

/-!
# Schedules preserving a cut and allowing one crossing per pass
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Routing

open Cslib QGCT.Cycles QGCT.Cycles.Switching
variable {I X J : Type*} {n : ℕ}

variable {R U : Set X} {D : Network Unit X} {g : Stage Unit X} {x y : X}

theorem inside (h : U ⊆ R) (hc : ∀ g ∈ D, Respects R g) :
    reach Set.univ D U ⊆ R := by
  induction D generalizing U with
  | nil => exact h
  | cons g D ih =>
    apply ih _ (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    rintro y ⟨x,hx,he⟩
    exact (hc g List.mem_cons_self x y he).mp (h hx)

theorem stays (D : Network Unit X) (h : x ∈ U) : x ∈ reach Set.univ D U := by
  induction D generalizing U with
  | nil => exact h
  | cons g D ih => exact ih (g.stationary Set.univ U h)

theorem crossing (hg : g ∈ D) (h : g.tag Set.univ x = g.tag Set.univ y) (hx : x ∈ U) :
    y ∈ reach Set.univ D U := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hg
  rw [reach_append,reach_cons]
  exact stays B ⟨x,stays A hx,h⟩

def passes (D : Network Unit X) : ℕ → Network Unit X
  | 0 => []
  | k+1 => passes D k ++ D

theorem passes_length (D : Network Unit X) (k : ℕ) : (passes D k).length = k * D.length := by
  induction k with
  | zero => simp [passes]
  | succ k ih => simp [passes,ih,Nat.succ_mul]

theorem safe (h : U ⊆ R) (hc : ∀ g ∈ D, Respects R g) (k : ℕ) :
    reach Set.univ (passes D k) U ⊆ R := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [passes,reach_append]
    exact inside ih hc

theorem step [DecidableEq X] {z : Bool} {k : ℕ} (hg : contact x y z ∈ D)
    (hz : z = true) (hx : x ∈ reach Set.univ (passes D k) U) :
    y ∈ reach Set.univ (passes D (k+1)) U := by
  rw [passes,reach_append]
  exact crossing hg (active hz) hx
end QGCT.Routing
