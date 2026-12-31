module

public import QGCT.Centered.Compression

/-!
# Rank clocks indexed by a menu of available signal sets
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

abbrev Menu (α : Type*) (L t : ℕ) := Fin L → Fin t → Set α

def Covers (T : Menu α L t) (c : Set α → ℕ) :=
  ∀ (a : Fin L) (S : Set α), c S ≤ a.val ↔ ∃ i, S ⊆ T a i

variable [NeZero t]

def inputTag (T : Menu α L t) (S : Set α) : Row L t → Row L t :=
  tagged (fun a => flag (T a) S)
def outputTag (T : Menu α L t) (S : Set α) : Row L t → Row L t :=
  tagged (fun a => flag (T a) S ∘ Laps.roll)

theorem menu_clock {T : Menu α L t} {cost : Set α → ℕ}
    (hc : Covers T cost) (hb : ∀ S, cost S ≤ L) (S : Set α) :
    ∃ c : Clock t (inputTag T S) (outputTag T S), c.shortCount = (L - cost S)*(2*t) := by
  let M := fun (a : Fin L) => a.val < cost S
  have hp (a : Fin L) : ¬ M a ↔ ∃ i, S ⊆ T a i :=
    (not_lt (a:=a.val) (b:=cost S)).trans (hc a S)
  let c := fun a => Classical.choice (flag_phase (M a) (hp a))
  refine ⟨assemble M (NeZero.pos t) c,?_⟩
  refine (short_assemble M (NeZero.pos t) c).trans ?_
  have hk : Fintype.card {a // ¬ M a} = L - cost S := threshold_card (hb S)
  refine congrArg₂ (· * ·) (Eq.trans ?_ hk) ?_
  · exact congrArg (@Fintype.card {a // ¬ M a}) (Subsingleton.elim _ _)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm t]
end QGCT.Centered
