module

public import QGCT.Centered.Layers

/-!
# All monotone integer tables from a fixed family of one-bit marks
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Cslib Matrix QGCT.Transport QGCT.GeometricComplexity QGCT.Cycles
variable {α Λ I J : Type*} {t : ℕ}

variable {L : ℕ}

abbrev Stack (α : Type*) (L t : ℕ) := Fin L → BinaryPool α (Fin t × Bool) (Fin t)
abbrev Row (L t : ℕ) := Fin L × Fin t × Bool
abbrev Tag (α : Type*) (L t : ℕ) := Fin L × Fin t × (α → Bool)

def source (B : Stack α L t) (S : Set α) : Row L t → Tag α L t :=
  tagged (fun a => (B a).source S)

def target (B : Stack α L t) (S : Set α) : Row L t → Tag α L t :=
  tagged (fun a => (B a).target S)

theorem threshold_card {k : ℕ} (h : k ≤ L) :
    Fintype.card {a : Fin L // ¬ a.val < k} = L-k := by
  let e : {a : Fin L // a.val < k} ≃ Fin k :=
    { toFun := fun a => ⟨a.val.val,a.property⟩
      invFun := fun a => ⟨⟨a.val,lt_of_lt_of_le a.isLt h⟩,a.isLt⟩
      left_inv := by intro a; rfl
      right_inv := by intro a; rfl }
  rw [Fintype.card_subtype_compl, Fintype.card_congr e, Fintype.card_fin, Fintype.card_fin]

def Realizes (B : Stack α L t) (cost : Set α → ℕ) :=
  ∀ S : Set α, ∃ c : Clock t (source B S) (target B S),
    c.shortCount = (L - cost S)*(2*t)

theorem realize [Fintype α] [DecidableEq α] [NeZero t] (cost : Set α → ℕ)
    (hm : Monotone cost) (h0 : cost ∅ = 0) (hb : ∀ S, cost S ≤ L)
    (ht : 2 ^ Fintype.card α ≤ t) :
    ∃ B : Stack α L t, Realizes B cost := by
  let M := fun (a : Fin L) (S : Set α) => a.val < cost S
  have hM (a : Fin L) : Monotone (M a) :=
    fun _ _ h => show M a _ → M a _ from fun h' => lt_of_lt_of_le h' (hm h)
  have he (a : Fin L) : ¬ M a ∅ := by simp [M,h0]
  choose B hB using fun a => universal_pool (hM a) (he a) ht
  refine ⟨B,fun S => ?_⟩
  let c := fun a => Classical.choice (hB a S)
  refine ⟨assemble (fun a => M a S) (NeZero.pos t) c,?_⟩
  refine (short_assemble (fun a => M a S) (NeZero.pos t) c).trans ?_
  have hk : Fintype.card {a // ¬ M a S} = L - cost S := threshold_card (hb S)
  refine congrArg₂ (· * ·) (Eq.trans ?_ hk) ?_
  · exact congrArg (@Fintype.card {a // ¬ M a S}) (Subsingleton.elim _ _)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm t]
end QGCT.Centered
