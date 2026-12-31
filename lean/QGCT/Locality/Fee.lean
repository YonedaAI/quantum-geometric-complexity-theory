module

public import QGCT.BooleanSemantics.Interaction
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Gate charges relative to an arbitrary background
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

def size (f : BooleanFunction n) : ℕ := complexity interpretation (single f)

def plus (f g : BooleanFunction n) : BooleanFunction n := fun x => f x ^^ g x

theorem plus_assoc (f g h : BooleanFunction n) :
    plus (plus f g) h = plus f (plus g h) := by
  funext x
  exact Bool.xor_assoc _ _ _

theorem cancel (f u : BooleanFunction n) : plus (plus f u) u = f := by
  funext x
  simp [plus]

structure Fee (n : ℕ) where
  value : Pool n → ℝ
  mono : Monotone value
  step (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ j, v j ∈ S) : value (insert (applyGate o v) S) ≤ value S + 1

namespace Fee

variable (p : Fee n) {S : Pool n} (hs : inputs n ⊆ S)

def relative (hS : inputs n ⊆ S) : Price n where
  value T := ⌈p.value (T ∪ S) - p.value S⌉₊
  mono _ _ h := Nat.ceil_mono (sub_le_sub (p.mono (Set.union_subset_union h Set.Subset.rfl)) le_rfl)
  free := by simp [Set.union_eq_self_of_subset_left hS]
  step T o v hv := by
    rw [Set.insert_union,Nat.ceil_le,Nat.cast_add,Nat.cast_one]
    have hh := p.step (T ∪ S) o v (fun j => Set.mem_union_left _ (hv j))
    linarith [Nat.le_ceil (p.value (T ∪ S) - p.value S)]

include hs in
theorem extend (f : BooleanFunction n) : p.value (insert f S) ≤ p.value S + size f := by
  have ht := (p.relative hs).circuit_bound f
  change ⌈p.value ({f} ∪ S) - p.value S⌉₊ ≤ size f at ht
  rw [Set.singleton_union,Nat.ceil_le] at ht
  linarith

include hs in
theorem pair {f u : BooleanFunction n} (hf : f ∈ S) (hu : u ∈ S) :
    p.value (insert (plus f u) S) ≤ p.value S + 4 := by
  have ht := BooleanSemantics.price_add_xor_le (p.relative hs) hf hu
  change ⌈p.value (insert (plus f u) S ∪ S) - p.value S⌉₊ ≤
    ⌈p.value (S ∪ S) - p.value S⌉₊ + 4 at ht
  rw [Set.insert_union,Set.union_self,sub_self,Nat.ceil_zero,zero_add,Nat.ceil_le] at ht
  push_cast at ht
  linarith

include hs in
theorem unmask (f u : BooleanFunction n) :
    p.value (insert f S) ≤ p.value (insert (plus f u) S) + size u + 4 := by
  let T := insert u (insert (plus f u) S)
  have hu := p.extend (hs.trans (Set.subset_insert (plus f u) S)) u
  have ht : S ⊆ T := (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  have hp := p.pair (hs.trans ht) (f := plus f u) (u := u)
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
  rw [cancel] at hp
  exact (p.mono (Set.insert_subset_insert ht)).trans (hp.trans (by unfold T; linarith))

end Fee

end QGCT.Locality
