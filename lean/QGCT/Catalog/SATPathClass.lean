module

public import QGCT.Catalog.SATPathUNSAT
public import QGCT.Catalog.SATCoinClass

/-!
# Quadratic threshold for SAT in co-nondeterministic time and space

The binary language is exactly Prefix.sat.language. The dual
statement is for its complement in CSLib NTISP. No witness length or
branching factor appears in the bound.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Paths

open Trail

variable {N : MultiTapeNTM k Bool Q} {x y z : List Bool}
  {a a' : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {l u v : List (MultiTapeTM k Bool Q)} {e : Bool}

open Filter Asymptotics

variable {L : Set (List Bool)} {t s : ℕ → ℕ}

def product (t s : ℕ → ℕ) (m : ℕ) := (s m+1)*(t m+1)

theorem absorb (k : ℕ) (Q : Type) (a b : ℕ) :
    ∃ C : ℕ, ∀ T S, costBits k Q (a*T+b) (a*S+b)*(a*T+b) ≤
      C*((S+1)*(T+1)) := by
  let K := Nat.size (3*(Nat.card Q+1)) + (3*k+2)
  let A := a+b+1
  refine ⟨K*A^2,fun T S => ?_⟩
  have ht : a*T+b ≤ A*(T+1) := by unfold A; nlinarith
  have hs : a*S+b+1 ≤ A*(S+1) := by unfold A; nlinarith
  have hb : costBits k Q (a*T+b) (a*S+b) ≤ K*(A*(S+1)) :=
    (Coins.width _ _ _ _).trans (Nat.mul_le_mul_left _ hs)
  exact (Nat.mul_le_mul hb ht).trans_eq (by ring)

theorem required (H : (sat.language : Set (List Bool)) ∈ coNTISP encBits t s) :
    ∃ C : ℕ, ∀ m : ℕ, 438 ≤ m → m^2 ≤ C*product t s m := by
  obtain ⟨k,Q,hQ,N,a,b,h⟩ := mem_NTISP_iff.mp (mem_coNTISP_iff.mp H)
  obtain ⟨C,hC⟩ := absorb k Q a b
  refine ⟨4*32*C,fun m hm => ?_⟩
  have hu := unsat (t := fun m => a*t m+b) (s := fun m => a*s m+b) h m
  calc
    _ ≤ (2*(m-219))^2 := Nat.pow_le_pow_left (by omega) _
    _ = 4*(m-219)^2 := by rw [mul_pow]; rfl
    _ ≤ 4*(32*(C*product t s m)) := Nat.mul_le_mul_left 4
      (hu.trans (Nat.mul_le_mul_left _ (hC _ _)))
    _ = _ := by ring

theorem excluded {ρ : ℕ → ℕ} {a : ℕ}
    (h : (fun m => (ρ m : ℝ)) =o[atTop] (fun m => (m:ℝ)^2)) :
    ¬ ∃ C : ℕ, ∀ m : ℕ, a ≤ m → m^2 ≤ C*ρ m := by
  rintro ⟨C,hC⟩
  have hc : 0 < (C:ℝ)+1 := by positivity
  obtain ⟨m,hm,ht⟩ := ((eventually_ge_atTop (a+1)).and
    (h.def (show (0:ℝ) < ((C:ℝ)+1)⁻¹ by positivity))).exists
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (sq_nonneg _)] at ht
  have hp : 0 < (m:ℝ)^2 := by
    have hm' : 0 < m := by omega
    positivity
  have hu := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg C)
  have hv : (C:ℝ) * (ρ m : ℝ) < (m:ℝ)^2 := by
    refine hu.trans_lt ?_
    rw [← mul_assoc,← div_eq_mul_inv]
    exact mul_lt_of_lt_one_left hp ((div_lt_one hc).mpr (by linarith))
  exact hv.not_ge (by exact_mod_cast hC m (by omega))

theorem littleO (h : (fun m => (product t s m : ℝ)) =o[atTop] (fun m => (m:ℝ)^2)) :
    (sat.language : Set (List Bool)) ∉ coNTISP encBits t s :=
  fun H => excluded h (required H)

theorem unsat_littleO (h : (fun m => (product t s m : ℝ)) =o[atTop] (fun m => (m:ℝ)^2)) :
    (sat.language : Set (List Bool))ᶜ ∉ NTISP encBits t s :=
  fun H => littleO h (mem_coNTISP_iff.mpr H)


end Paths

end QGCT.Catalog.Split
