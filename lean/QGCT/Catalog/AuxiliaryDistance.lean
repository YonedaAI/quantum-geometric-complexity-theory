module

public import QGCT.Catalog.Rotation

/-!
# Triangle inequality for one-extra-wire gate counts

Compute a middle function from one promised wire and then use it as the
extra wire for another circuit. The price dual proves the inequality
directly, with no loss of gates.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Auxiliary

/-- The cost of producing f given the additional wire g. -/
def dist (f g : BooleanFunction m) := (price g).value {f}

theorem dist_self (f : BooleanFunction m) : dist f f = 0 := price_zero f

theorem dist_le (f g : BooleanFunction m) :
    dist f g ≤ complexity interpretation (single f) := (price g).circuit_bound f

/-- Price increase after freely supplying a background containing the inputs. -/
def over (p : Price m) (Y : Pool m) (hy : inputs m ⊆ Y) : Price m where
  value S := p.value (S ∪ Y) - p.value Y
  mono := fun _ _ h => Nat.sub_le_sub_right (p.mono (Set.union_subset_union h Set.Subset.rfl)) _
  free := by rw [Set.union_eq_self_of_subset_left hy,Nat.sub_self]
  step S o v hv := by
    rw [Set.insert_union]
    have := p.step (S ∪ Y) o v (fun i => Or.inl (hv i))
    omega

theorem over_zero (p : Price m) (g : BooleanFunction m) :
    (over p (insert g (inputs m)) (Set.subset_insert _ _)).value (insert g (inputs m)) = 0 :=
  by simp [over]

theorem include_inputs (g : BooleanFunction m) (S : Pool m) :
    (price g).value (S ∪ inputs m) = (price g).value S := by
  apply le_antisymm _ ((price g).mono Set.subset_union_left)
  let p := over (price g) (inputs m) Set.Subset.rfl
  have he (T : Pool m) : p.value T = (price g).value (T ∪ inputs m) := by
    simp [p,over,(price g).free]
  have hz : p.value (insert g (inputs m)) = 0 := by
    rw [he,Set.insert_union,Set.union_self]
    exact cost_zero _
  rw [← he]
  exact price_greatest p hz S

theorem triangle (f g h : BooleanFunction m) :
    dist f h ≤ dist f g + dist g h := by
  let Y := insert g (inputs m)
  have hY : (price h).value Y = dist g h := by
    simpa only [Set.singleton_union,Y,dist] using include_inputs h {g}
  have hs := price_greatest _ (over_zero (price h) g) {f}
  change (price h).value ({f} ∪ Y) - (price h).value Y ≤ dist f g at hs
  have hf : dist f h ≤ (price h).value ({f} ∪ Y) := (price h).mono Set.subset_union_left
  omega

theorem dist_rename (σ : Equiv.Perm (Fin m)) (f g : BooleanFunction m) :
    dist (rename σ f) (rename σ g) = dist f g := by
  unfold dist
  rw [← move_singleton,price_move]

theorem rename_mul (σ τ : Equiv.Perm (Fin m)) (f : BooleanFunction m) :
    rename (σ * τ) f = rename σ (rename τ f) := rfl

theorem rename_one (f : BooleanFunction m) : rename 1 f = f := rfl

/-- A subadditive cost on the group of actual input permutations. -/
def displacement (f : BooleanFunction m) (σ : Equiv.Perm (Fin m)) :=
  dist f (rename σ f)

theorem displacement_mul (f : BooleanFunction m) (σ τ : Equiv.Perm (Fin m)) :
    displacement f (σ * τ) ≤ displacement f σ + displacement f τ := by
  unfold displacement
  rw [rename_mul]
  simpa only [dist_rename] using triangle f (rename σ f) (rename σ (rename τ f))

theorem displacement_one (f : BooleanFunction m) : displacement f 1 = 0 := dist_self _

end Auxiliary

end QGCT.Catalog
