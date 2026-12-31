module

public import QGCT.Entropy.TypesBasic

/-!
# Balanced fibers and the exact type-class formula

A permutation preserving a reading acts independently on each fiber of
that reading. Translating by a chosen permutation identifies its stabilizer
with the preimage of the corresponding word. This counts every fiber,
including the case of symbols absent from the source.
-/

@[expose] public section

noncomputable section

namespace QGCT.Entropy.Types

open scoped Classical BigOperators

variable {Ω β : Type*}

section Symmetries

variable (X : Ω → β)

abbrev Stabilizer := {σ : Equiv.Perm Ω // ∀ a, X (σ a) = X a}
abbrev FiberPerms := ∀ y : β, Equiv.Perm {a // X a = y}

/-- Permute each fiber independently, then forget the fiber labels. -/
def assemble (e : FiberPerms X) : Stabilizer X :=
  ⟨(Equiv.sigmaFiberEquiv X).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv X)),
    fun a => (e (X a) ⟨a, rfl⟩).property⟩

theorem assemble_apply (e : FiberPerms X) (y : β) (a : {a // X a = y}) :
    (assemble X e).val a = (e y a).val := by
  rcases a with ⟨a, rfl⟩
  rfl

def restrict (σ : Stabilizer X) : FiberPerms X :=
  fun _ => Equiv.subtypeEquiv σ.val (fun a => by rw [σ.property a])

def stabilizerEquiv : FiberPerms X ≃ Stabilizer X where
  toFun := assemble X
  invFun := restrict X
  left_inv e := by
    funext y
    apply Equiv.Perm.ext
    intro a
    exact Subtype.ext (assemble_apply X e y a)
  right_inv σ := by
    apply Subtype.ext
    exact Equiv.Perm.ext fun _ => rfl

/-- Every orbit fiber is a translate of the stabilizer. -/
def translateEquiv (σ : Equiv.Perm Ω) :
    {ρ : Equiv.Perm Ω // (fun a => X (ρ a)) = (fun a => X (σ a))} ≃ Stabilizer X where
  toFun ρ := ⟨σ.symm.trans ρ.val, fun a => by
    change X (ρ.val (σ.symm a)) = X a
    simpa only [σ.apply_symm_apply] using congrFun ρ.property (σ.symm a)⟩
  invFun e := ⟨σ.trans e.val, funext (fun a => e.property (σ a))⟩
  left_inv ρ := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro a
    simp
  right_inv e := by
    apply Subtype.ext
    apply Equiv.Perm.ext
    intro a
    simp

def replicatedFiber (k : ℕ) (y : β) :
    {a : Ω × Fin k // X a.1 = y} ≃ Fin k × {a // X a = y} where
  toFun a := (a.val.2, ⟨a.val.1, a.property⟩)
  invFun a := ⟨(a.2.val, a.1), a.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Symmetries

section Counts

variable [Fintype Ω] [DecidableEq Ω] [Fintype β] [DecidableEq β]

theorem stabilizer_card (X : Ω → β) :
    Fintype.card (Stabilizer X) = ∏ y, (count X y).factorial := by
  rw [← Fintype.card_congr (stabilizerEquiv X), Fintype.card_pi]
  simp only [Fintype.card_perm, count]

theorem fiber_card (k : ℕ) (X : Ω → β) (σ : Source Ω k) :
    Fintype.card {ρ // word k X ρ = word k X σ} =
      ∏ y, (k * count X y).factorial := by
  let Y : Ω × Fin k → β := fun a => X a.1
  have h := Fintype.card_congr (translateEquiv Y σ)
  rw [stabilizer_card] at h
  have he (y : β) : count Y y = k * count X y := by
    have ht := Fintype.card_congr (replicatedFiber X k y)
    rw [Fintype.card_prod, Fintype.card_fin] at ht
    exact ht
  simp only [he] at h
  exact h

omit [Fintype β] [DecidableEq Ω] in
theorem range_card_mul (X : Ω → β) (d : ℕ) (h : ∀ x, count X (X x) = d) :
    Fintype.card (Set.range X) * d = Fintype.card Ω := by
  let Y := Set.rangeFactorization X
  have he (y : Set.range X) : count Y y = d := by
    rcases y with ⟨_, x, rfl⟩
    have hs : count Y (Y x) = count X (X x) := Fintype.card_congr
      (Equiv.subtypeEquiv (Equiv.refl _) (fun _ => Subtype.ext_iff))
    exact hs.trans (h x)
  have ht := sum_count Y
  simp only [he, Finset.sum_const, Finset.card_univ, smul_eq_mul] at ht
  exact ht

/-- Quasi-uniformity holds for every reading, including tuple-valued ones. -/
theorem balanced (k : ℕ) (X : Ω → β) (σ : Source Ω k) :
    Fintype.card (Set.range (word k X)) *
      Fintype.card {ρ // word k X ρ = word k X σ} = Fintype.card (Source Ω k) := by
  apply range_card_mul
  intro ρ
  exact (fiber_card k X ρ).trans (fiber_card k X σ).symm

/-- Multinomial coefficient identity without division or rounding. -/
theorem type_count (k : ℕ) (X : Ω → β) :
    Fintype.card (Set.range (word k X)) * (∏ y, (k * count X y).factorial) =
      (k * Fintype.card Ω).factorial := by
  have h := balanced k X (Equiv.refl _)
  rw [fiber_card, Fintype.card_perm, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm _ k] at h
  exact h

end Counts

end QGCT.Entropy.Types
