module

public import QGCT.Gap.GuardPack

/-!
# Exact overhead and amplified gaps for vector-valued circuits

Simultaneous substitution of all comparison outputs
translates the entire joint budget region. The gap estimate
retains the savings of the shared old computation.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Pack

variable {L : List (Wire r × ℕ)}


theorem cost (h : Valid L) (U : Pool r) :
    poolCost (outputs L U) = poolCost (demand L U) + extra L := by
  induction L generalizing U with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨g,m⟩ := a
    change poolCost (replace (g ∘ baseRow L) (outputs L U) m) = _
    rw [replace_exact (lifted h.head L),← outputs_insert,ih h.tail,demand,extra_cons,add_assoc]

theorem resources (h : Valid L) (U : Pool r) (k b t : ℕ) :
    Resources (outputs L U) (k+extra L) (b+extra L) t ↔ Resources (demand L U) k b t := by
  induction L generalizing U with
  | nil => rfl
  | cons a L ih =>
    obtain ⟨g,m⟩ := a
    change Resources (replace (g ∘ baseRow L) (outputs L U) m) _ _ _ ↔ _
    rw [extra_cons,← add_assoc,← add_assoc,replace_resources (lifted h.head L),
      ← outputs_insert,ih h.tail,demand]

theorem batch (L : List (Wire r × ℕ)) (U : Pool r) (N : ℕ) :
    batchCost (outputs L U) N + total L*(N/2) ≤ batchCost (demand L U) N + N*extra L := by
  induction L generalizing U with
  | nil => simp [outputs,demand,total,extra]; exact le_rfl
  | cons a L ih =>
    obtain ⟨g,m⟩ := a
    have hh := replace_batch (g ∘ baseRow L) (outputs L U) m N
    rw [← outputs_insert] at hh
    change batchCost (replace (g ∘ baseRow L) (outputs L U) m) N + _ ≤ _
    rw [total_cons,Nat.add_mul,demand,extra_cons,Nat.mul_add]
    have := ih (insert g U)
    omega

theorem price (L : List (Wire r × ℕ)) (U : Pool r) :
    maximumPrice (outputs L U) + total L/2 ≤ maximumPrice (demand L U) + extra L := by
  induction L generalizing U with
  | nil => simp [outputs,demand,total,extra]; exact le_rfl
  | cons a L ih =>
    obtain ⟨g,m⟩ := a
    have hh := replace_price (g ∘ baseRow L) (outputs L U) m
    rw [← outputs_insert] at hh
    change maximumPrice (replace (g ∘ baseRow L) (outputs L U) m) + _ ≤ _
    rw [total_cons,demand,extra_cons,Nat.cast_add,Nat.cast_add]
    linarith only [hh,ih (insert g U)]

theorem gap (h : Valid L) (U : Pool r) :
    (poolCost (demand L U) : ℝ) - maximumPrice (demand L U) + total L/2 ≤
      (poolCost (outputs L U) : ℝ) - maximumPrice (outputs L U) := by
  rw [cost h,Nat.cast_add]
  linarith only [price L U]

theorem savings (h : Valid L) (U : Pool r) (N : ℕ) :
    batchCost (outputs L U) N + N*poolCost (demand L U) + total L*(N/2) ≤
      N*poolCost (outputs L U) + batchCost (demand L U) N := by
  rw [cost h,Nat.mul_add]
  have := batch L U N
  omega

/-- Even when old outputs coincide as truth tables, each list
entry is replaced by two distinct, genuinely new outputs. -/
theorem complete (h : Valid L) :
    let U : Pool r := {g | ∃ m, (g,m) ∈ L}
    let V := outputs L ∅
    V.ncard = 2*L.length ∧
      (∀ w, w ∘ baseRow L ∉ V) ∧
      poolCost V = poolCost U + extra L ∧
      (∀ k b t, Resources V (k+extra L) (b+extra L) t ↔ Resources U k b t) ∧
      (∀ N, batchCost V N + total L*(N/2) ≤ batchCost U N + N*extra L) ∧
      maximumPrice V + total L/2 ≤ maximumPrice U + extra L := by
  have hd := demand_eq L ∅
  rw [Set.union_empty] at hd
  dsimp only
  rw [← hd]
  refine ⟨by rw [count h,Set.ncard_empty,zero_add],?_,cost h _,resources h _,batch L _,price L _⟩
  intro w hw
  exact (old_columns h ∅ w).mp hw

end Pack

end QGCT.Gap.PairTests.Isolation.Guard
