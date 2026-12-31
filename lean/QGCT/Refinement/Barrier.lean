module

public import QGCT.Refinement.Coverage

/-!
# Every legal optimized Frobenius rank price is linear on singleton outputs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

open Matrix Cslib
open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber

open QGCT.Transport
variable {n j k d : ℕ}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H
local notation "V" => (Q → BitString n)
local notation "Index" => CosetSection H × BooleanFunction j × Gal(Extension K p l / K)
variable {F G : BitString n → BitString j}
set_option synthInstance.maxSize 1024

local notation "Γ" => Gal(Extension K p l / K)

open Cslib.Circuits Cslib.Circuits.Boolean
variable {m : ℕ} (e : Fin j ≃ BooleanFunction m)
  (L R : BooleanFunction m → BooleanFunction n)

def tariff (S : Pool m) := loss h (tags e L S) (tags e R S)

theorem tariff_step (hc : ParallelTables L R) (S : Pool m) (f : BooleanFunction m) :
    4 * tariff h e L R S + edits Q (tags e L (insert f S)) (tags e R (insert f S)) ≤
      4 * tariff h e L R (insert f S) + edits Q (tags e L S) (tags e R S) := by
  have he := price_step h (counts_tags e L R hc (insert f S)) (split_tags e L R S f)
  rw [trim_insert,trim_insert] at he
  exact he

/-- The optimizer can change with the entire pool. Only the gate
inequality in the smallest context is used. -/
theorem tariff_ceiling (hc : ParallelTables L R) {b : ℝ} (hb : 0 ≤ b)
    (hfree : tariff h e L R (inputs m) = 0)
    (hstep : ∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction m),
      (tariff h e L R (insert (applyGate o v) (Set.range v)) : ℝ) ≤
        (tariff h e L R (Set.range v) : ℝ) + b)
    (f : BooleanFunction m) :
    (tariff h e L R {f} : ℝ) ≤ (40 + 2816*m)*(4*b) := by
  apply le_trans (Nat.cast_le.mpr (loss_le_edits h (counts_tags e L R hc {f})))
  apply edits_ceiling e L R Q _ (by positivity)
  · have hh := edits_le_loss h (counts_tags e L R hc (inputs m))
    unfold tariff at hfree
    rw [hfree] at hh
    omega
  · intro o v
    have ht := tariff_step h e L R hc (Set.range v) (applyGate o v)
    have hd := Nat.cast_le (α:=ℝ) |>.mpr ht
    push_cast at hd
    linarith only [hd,hstep o v]
end QGCT.Refinement
