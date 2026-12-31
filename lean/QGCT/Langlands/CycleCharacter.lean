module

public import QGCT.Langlands.TwistedTensor
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The finite twisted character formula

Factor the trace of a permuted tensor product over the orbits of the slot
permutation. A cycle contributes the trace of the ordered matrix product
around it. The quotient includes fixed points, and the formula holds with
no chosen cycle decomposition supplied by the caller.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset Function

namespace QGCT.Langlands

variable {I X R : Type*} {σ : Equiv.Perm I}

/-- All cycles, including those of length one. -/
abbrev Cycles (σ : Equiv.Perm I) := Quotient (Equiv.Perm.SameCycle.setoid σ)

/-- The length of a cycle is the least return time of its representative. -/
noncomputable def cycleLength (q : Cycles σ) : ℕ := minimalPeriod σ q.out

/-- Enumerate the slots of one cycle, starting at its chosen representative. -/
noncomputable def slot (q : Cycles σ) (i : Fin (cycleLength q)) : I := σ^[i.val] q.out

theorem slot_cycle (q : Cycles σ) (i : Fin (cycleLength q)) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid σ) (slot q i) = q := by
  refine Eq.trans ?_ q.out_eq
  apply Quotient.sound
  change σ.SameCycle (σ^[i.val] q.out) q.out
  rw [← Equiv.Perm.coe_pow, Equiv.Perm.sameCycle_pow_left]

theorem slot_injective (q : Cycles σ) : Injective (slot q) := by
  intro i j h
  exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
    (f := σ) (x := q.out) i.isLt j.isLt).mp h)

theorem slot_rotate (q : Cycles σ) (i : Fin (cycleLength q)) :
    σ (slot q i) = slot q (finRotate _ i) := by
  unfold slot
  have hlen : cycleLength q ≠ 0 := i.neZero.out
  have hc : (finRotate _ i).val = (i.val + 1) % cycleLength q := by
    generalize cycleLength q = n at i hlen ⊢
    cases n with
    | zero => contradiction
    | succ n =>
      rw [coe_finRotate]
      split
      · subst i
        simp
      · rw [Nat.mod_eq_of_lt]
        have hlt := i.isLt
        have hne : i.val ≠ n := fun he => by
          have : i = Fin.last n := Fin.ext he
          contradiction
        omega
  rw [hc]
  change σ (σ^[i.val] q.out) = σ^[(i.val + 1) % minimalPeriod σ q.out] q.out
  rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']

section Finite

variable [Fintype I]

theorem cycleLength_pos (q : Cycles σ) : 0 < cycleLength q := by
  have hp : IsPeriodicPt σ (orderOf σ) q.out := by
    change σ^[orderOf σ] q.out = q.out
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  exact hp.minimalPeriod_pos (orderOf_pos σ)

theorem slots_bijective (σ : Equiv.Perm I) :
    Bijective (fun p : Σ q : Cycles σ, Fin (cycleLength q) => slot p.1 p.2) := by
  constructor
  · rintro ⟨q, i⟩ ⟨q', j⟩ (h : slot q i = slot q' j)
    have he : q = q' := by
      exact (slot_cycle q i).symm.trans ((congrArg
        (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) h).trans (slot_cycle q' j))
    subst q'
    rw [slot_injective q h]
  · intro x
    let q : Cycles σ := Quotient.mk _ x
    have h : σ.SameCycle q.out x := Quotient.exact q.out_eq
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨⟨q, ⟨n % cycleLength q, Nat.mod_lt _ (cycleLength_pos q)⟩⟩, ?_⟩
    change σ^[n % minimalPeriod σ q.out] q.out = x
    rw [iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow]
    exact hn

/-- A permutation canonically splits into rotations up to the choice of one
starting point per cycle. -/
noncomputable def cycleSlots (σ : Equiv.Perm I) :
    (Σ q : Cycles σ, Fin (cycleLength q)) ≃ I :=
  Equiv.ofBijective _ (slots_bijective σ)

end Finite

section Character

variable [Fintype X] [DecidableEq X] [CommSemiring R]

/-- A positive-length form of the rotation formula, useful with a length
specified by the minimal period of a point. -/
theorem trace_twistedTensor_rotate_pos {n : ℕ} (hn : 0 < n) (A : Fin n → Matrix X X R) :
    (twistedTensor (finRotate n) A).trace = (List.ofFn A).prod.trace := by
  cases n with
  | zero => contradiction
  | succ n => exact trace_twistedTensor_rotate A

/-- Product taken in cyclic order, before taking the trace. -/
noncomputable def cycleProduct (A : I → Matrix X X R) (q : Cycles σ) : Matrix X X R :=
  (List.ofFn fun i => A (slot q i)).prod

variable [Fintype I] [DecidableEq I]

open scoped Classical in
/-- Finite character formula for arbitrary slot permutations. An empty set
of slots contributes the empty product, and singleton orbits contribute the
ordinary traces of their local matrices. -/
theorem trace_twistedTensor_cycles (σ : Equiv.Perm I) (A : I → Matrix X X R) :
    (twistedTensor σ A).trace = ∏ q : Cycles σ, (cycleProduct A q).trace := by
  classical
  have hq (q : Cycles σ) :
      (cycleProduct A q).trace =
        ∑ z : Fin (cycleLength q) → X, ∏ i, A (slot q i) (z i) (z (finRotate _ i)) :=
    (trace_twistedTensor_rotate_pos (cycleLength_pos q) (fun i => A (slot q i))).symm
  simp_rw [hq]
  rw [Fintype.prod_sum]
  let e : (I → X) ≃ ((q : Cycles σ) → Fin (cycleLength q) → X) :=
    ((cycleSlots σ).symm.arrowCongr (Equiv.refl X)).trans
      (Equiv.piCurry (fun (q : Cycles σ) (_ : Fin (cycleLength q)) => X))
  unfold Matrix.trace
  apply Fintype.sum_equiv e
  intro x
  rw [Matrix.diag_apply, twistedTensor_apply, ← (cycleSlots σ).prod_comp, Fintype.prod_sigma]
  apply prod_congr rfl
  intro q _
  apply prod_congr rfl
  intro i _
  change A (slot q i) (x (slot q i)) (x (σ (slot q i))) =
    A (slot q i) (x (slot q i)) (x (slot q (finRotate _ i)))
  rw [slot_rotate]

end Character

end QGCT.Langlands
