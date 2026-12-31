module

public import QGCT.Gap.Coloring

/-!
# Every gate applied to an initial pool supplies a stable set

A pool is initial while all its wires are monotone and self-dual.
Record which test paths gained a drop from a gate applied at such
a pool. A NOT can gain on two paths only when their endpoints
overlap, by monotonicity and self-duality of its operand.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Fan

variable {V : Type} {G : V → V → Prop} {n c e : ℕ} {S T : Pool n}
  {A B C : Multiset (Pool n)}

structure Diagram (G : V → V → Prop) (n : ℕ) where
  path : V → Path n
  disjoint : ∀ u v, G u v → (path u).d ≤ mirror (path v).d

namespace Diagram

variable (D : Diagram G n)

def gain (T : Pool n) : Set V := {v | 0 < Fan.charge (D.path v) T}

theorem stable (hs : initial S) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) : Stable G (D.gain (insert (applyGate o v) S)) := by
  by_cases ho : o = .not
  · subst o
    have hit (j) (hj : j ∈ D.gain (insert (applyGate .not v) S)) :
        v 0 (D.path j).d = true := by
      by_contra hh
      exact (Nat.ne_of_gt hj) (first_not _ (hv 0) hs hh)
    intro i hi j hj h
    have hw := hs.2 _ (hv 0) (D.disjoint _ _ h)
    rw [hs.1 _ (hv 0),hit j hj,hit i hi] at hw
    exact Bool.false_ne_true (Bool.le_iff_imp.mp hw rfl)
  intro i hi
  exact False.elim ((Nat.ne_of_gt hi) (first_gate _ hs o ho v hv))

def Tally (A B : Multiset (Pool n)) (c : ℕ) : Prop :=
  ∃ L : Multiset (Set V), Valid G L ∧
    mass (activation 2) B ≤ mass (activation 2) A + L.card ∧
    ∀ v, mass (Fan.charge (D.path v)) B + mass (absent v) L ≤ mass (Fan.charge (D.path v)) A + c

theorem free (ha : mass (activation 2) B ≤ mass (activation 2) A)
    (hp : ∀ v, mass (Fan.charge (D.path v)) B ≤ mass (Fan.charge (D.path v)) A) :
    D.Tally A B 0 :=
  ⟨0,valid_nil _,by simpa using ha,fun v => by simpa using hp v⟩

theorem gate_tally (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) : D.Tally {S} {insert (applyGate o v) S} 1 := by
  let T := insert (applyGate o v) S
  by_cases hs : initial S
  · refine ⟨{D.gain T},valid_single.mpr (D.stable hs _ v hv),?_,?_⟩
    · simp only [mass_single,Multiset.card_singleton,activation]
      split_ifs <;> omega
    intro i
    simp only [mass_single,absent,gain,Set.mem_ofPred_eq,T]
    have := Fan.charge_step (D.path i) S o v hv
    split <;> omega
  refine ⟨0,valid_nil _,?_,?_⟩
  · simp only [mass_single,activation]
    split_ifs <;> omega
  intro i
  simpa using Fan.charge_step (D.path i) S o v hv

variable {D}

theorem Tally.right (h : D.Tally A B c) (Z : Multiset (Pool n)) : D.Tally (A+Z) (B+Z) c := by
  obtain ⟨L,hl,h₁,h₂⟩ := h
  refine ⟨L,hl,by rw [mass_add,mass_add]; omega,?_⟩
  intro i
  rw [mass_add,mass_add]
  specialize h₂ i
  omega

theorem Tally.trans (h : D.Tally A B c) (h' : D.Tally B C e) : D.Tally A C (c+e) := by
  obtain ⟨L,hl,h₁,h₂⟩ := h
  obtain ⟨K,hk,h₃,h₄⟩ := h'
  refine ⟨L+K,valid_add.mpr ⟨hl,hk⟩,by rw [Multiset.card_add]; omega,?_⟩
  intro i
  rw [mass_add]
  specialize h₂ i
  specialize h₄ i
  omega

end Diagram

end QGCT.Gap.Slices.Colors
