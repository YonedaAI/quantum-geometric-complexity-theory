module

public import QGCT.Catalog.Auxiliary

/-!
# Exact covariance under reindexing input wires

Renaming coordinates induces a bijection of functions and an order
isomorphism of pools. Both ordinary gate count and the one-extra-wire
price are covariant for this operation.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Auxiliary

variable (σ : Equiv.Perm (Fin m))

def rename (σ : Equiv.Perm (Fin m)) (f : BooleanFunction m) : BooleanFunction m :=
  fun x => f (x ∘ σ)

def move (σ : Equiv.Perm (Fin m)) (S : Pool m) : Pool m := (rename σ) '' S

theorem inverse (f : BooleanFunction m) : rename σ.symm (rename σ f) = f := by
  funext x
  simp [rename,Function.comp_def]

theorem move_inverse (S : Pool m) : move σ.symm (move σ S) = S := by
  unfold move
  rw [Set.image_image]
  simp only [inverse,Set.image_id']

theorem move_mono : Monotone (move σ) := fun _ _ h => Set.image_mono h

theorem move_subset {S T : Pool m} : move σ S ⊆ move σ T ↔ S ⊆ T := by
  refine ⟨fun h => ?_,fun h => move_mono σ h⟩
  simpa only [move_inverse] using move_mono σ.symm h

theorem move_insert (S : Pool m) (f : BooleanFunction m) :
    move σ (insert f S) = insert (rename σ f) (move σ S) :=
  Set.image_insert_eq

theorem move_singleton (f : BooleanFunction m) : move σ {f} = {rename σ f} :=
  Set.image_singleton

theorem move_inputs : move σ (inputs m) = inputs m := by
  ext f
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨σ i,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,⟨σ.symm i,rfl⟩,funext fun x => congrArg x (σ.apply_symm_apply i)⟩

/-- A price and its exact coordinate renaming. -/
def swapPrice (p : Price m) : Price m :=
  pull p (fun x => x ∘ σ) (by
    change p.value (move σ (inputs m)) = 0
    rw [move_inputs,p.free])

theorem cost_le_move (S : Pool m) :
    poolCost (move σ S) ≤ poolCost S :=
  greatest_price S (swapPrice σ (optimalPrice m))

theorem cost_move (S : Pool m) :
    poolCost (move σ S) = poolCost S := by
  apply le_antisymm (cost_le_move σ S)
  simpa only [move_inverse] using cost_le_move σ.symm (move σ S)

theorem price_le_move (g : BooleanFunction m) (S : Pool m) :
    (price (rename σ g)).value (move σ S) ≤ (price g).value S := by
  have hz : (swapPrice σ (price (rename σ g))).value (insert g (inputs m)) = 0 := by
    change (price (rename σ g)).value (move σ (insert g (inputs m))) = 0
    rw [move_insert,move_inputs]
    exact cost_zero _
  exact price_greatest _ hz S

theorem price_move (g : BooleanFunction m) (S : Pool m) :
    (price (rename σ g)).value (move σ S) = (price g).value S := by
  apply le_antisymm (price_le_move σ g S)
  simpa only [inverse,move_inverse] using price_le_move σ.symm (rename σ g) (move σ S)

theorem free_renamed (g : BooleanFunction m) :
    (price (rename σ g)).value {rename σ g} = 0 :=
  price_zero _

end Auxiliary

end QGCT.Catalog
