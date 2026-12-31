module

public import QGCT.Quantum.CounterVariation

/-!
# The table weight is independent of the vertex and port labels
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Counter

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Token QGCT.Quantum.Token.Node

variable {m : ℕ} {I P : Type} {X Y : I → P → Bool}
    {σ τ : Perm P} {u v : Node I P}

open scoped Classical

def permute (σ : Perm P) : Node I P → Node I P
  | .port p => .port (σ p)
  | v => v

def columnsPerm (σ : Perm P) : Perm (Node I P) where
  toFun := permute σ
  invFun := permute σ.symm
  left_inv v := by cases v <;> simp [permute]
  right_inv v := by cases v <;> simp [permute]

lemma transport (ρ : Perm P) (he : ∀ p, ρ (σ p) = τ p) (ha : Arc σ X Y u v) :
    Arc τ X Y u (permute ρ v) := by
  cases ha with
  | link p => rw [permute,he];exact .link _
  | incoming i p h => exact .incoming _ _ h
  | outgoing i p h => rw [permute,he];exact .outgoing _ _ h
  | bc i => exact .bc _
  | cb i => exact .cb _
  | cd i => exact .cd _
  | de i => exact .de _
  | ed i => exact .ed _
  | ef i => exact .ef _
  | fe i => exact .fe _
  | bb i j => exact .bb _ _
  | fb i j => exact .fb _ _
  | bt i => exact .bt _
  | ft i => exact .ft _
  | tf i => exact .tf _

lemma arc_iff (σ : Perm P) : Arc σ X Y u (permute σ v) ↔ Arc 1 X Y u v := by
  constructor
  · intro h
    have h' := transport (τ:=1) σ.symm (fun _ => σ.symm_apply_apply _) h
    rw [show permute σ.symm (permute σ v) = v from (columnsPerm σ).left_inv v] at h'
    exact h'
  exact transport σ (fun _ => rfl)

variable [Fintype I] [Fintype P]

def rawCount (X Y : I → P → Bool) :=
  ∑ uv : Node I P × Node I P, if Arc 1 X Y uv.1 uv.2 then 1 else 0

lemma weight_eq (g : Node I P ≃ Fin m) (σ : Perm P) (X Y : I → P → Bool) :
    count (matrix g σ X Y) = rawCount X Y := by
  let e := (g.prodCongr ((columnsPerm σ).trans g)).trans finProdFinEquiv
  rw [count,← Equiv.sum_comp e,rawCount]
  apply sum_congr rfl
  rintro ⟨u,v⟩ _
  change (matrix g σ X Y (entry g u (permute σ v))).toNat =
    if Arc 1 X Y u v then 1 else 0
  have he := (matrix_entry g σ X Y u (permute σ v)).trans (arc_iff σ)
  cases h : matrix g σ X Y (entry g u (permute σ v)) <;> simp [← he,h]

end QGCT.Quantum.Counter
